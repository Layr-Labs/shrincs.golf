-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `seg4` uses `quad61` helper (`IDX_QUAD61 = 129`) and nibble-packed `lui x6, 0x83853` loop for `seg4_h0` (16 words freed in `hlpSeg45` for `hlpBMLQuot` at `0x1c04`).
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): the packer base is 0x19f8; the piece indices are recomputed from their unchanged addresses (`IDX_MULHI` new); `packCode_eq`.
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): stage 3's dispatch runs in two pieces at 0x15ec and 0x25f8 (`seg3dA`, `seg3dB`, `IDX_D1`, `IDX_D2`, `IDX_BLKHI`); `stage3_disp_run` splits its symbolic block; `pack_run` takes the pieces; the packer is 52 words.
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): stage 3's setup and slot loop move to 0x1afc ahead of stage 4 (`K4` = 2^62 - 5385, `seg3j`, `seg3b`); stage 3 jumps there; the packer is 61 words.
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): stage 4 moves to 0x1afc (`K4`, wrapped `IDX_SEG4`/`IDX_SEG5`, `IDX_QUADHI`, `seg4j`, `seg45_eq`, `stage4_body_run`); `pack_run` takes it as a separate code fact; the packer is 70 words.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): `seg5` is a jump to its pieces at 0x2414 (`seg5a`) and 0x25d8 (`seg5b`), wrapped indices `IDX_S5*`; `stage5_body_run` + `stage5_run`; `pack_run` takes the pieces; the packer is 142 words.
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): `seg6` moves to 0x2550 (`seg6_eq`, wrapped `IDX_UNPACK` = 2^62 - 4664, `IDX_PPJ`, `IDX_EMIT_HI`); `pack_run` takes it as a separate code fact; the packer is 166 words.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): `emit_pair` and the quad routine move to 0x156c (`packTail` = `hlpPackTail`, wrapped indices `IDX_EMIT_PAIR` = 2^62 - 5681); `pack_path` ends with a jump to `emit_pair`; `pack_run` takes the moved callees as a separate code fact; the packer is 200 words.
-- Modified 2026-12-18 (Yukon, R1: packer route table): stage 3 reads the 36 route operands from `routeTab` at 0xfdf000 (`RouteTabAt`) in a 5-word slot loop after a 4-word pointer setup, instead of 96 `lui`/`jal` pairs and three shared-tail jumps; the packer is 231 words (stage 4 onwards moves down by 192 words).
-- Modified 2026-12-17. Relink the PR 1008 signer for the 69-word header adapted from PR 1007.
-- Adapted the packed quad routine and proofs from Sikloon-btc, Yukon PR 994.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the operand fields are re-cut (radix 3 gets 8 bits) so that the digits 7..10 use the quad routine too; the code behind them moves down by 13 words.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the quad routine ends by jumping into muladd, each path quad is three words and the chain loop calls the same routine; the code behind moves down by 22 more words.
-- Modified 2026-12-17 (Yukon, packed path quads): the nine path quads call one shared routine with their four radices packed into a single operand; the code behind them moves down by 107 words and the routine ends the packer.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, shared route tails): the four routes keep only their distinct slots (96 instead of 144) and jump into the common tails; the code behind stage 3 moves down by 96 words.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Pack slot arguments in one LUI and share unpacking across all four routes.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.MulAddCode

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

namespace RvsPackP

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def encADDI (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7

def encLD (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7

def encLUI (rd : BitVec 5) (imm20 : BitVec 20) : BitVec 32 :=
  imm20 ++ rd ++ 0x37#7

def encJAL (rd : BitVec 5) (imm : BitVec 21) : BitVec 32 :=
  imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
    imm.extractLsb' 12 8 ++ rd ++ 0x6f#7

def encLI31 (rd : BitVec 5) (val : Nat) : List (BitVec 32) :=
  let hi : Nat := (val + 2048) / 4096
  let lo : BitVec 12 := BitVec.ofNat 12 (val % 4096)
  [encLUI rd (BitVec.ofNat 20 hi), encADDI rd rd lo]

def W_MUL_11_5 : BitVec 32 := 0x025585b3#32
def W_ADD_11_5 : BitVec 32 := 0x005585b3#32
def W_RET_T6   : BitVec 32 := 0x000f8067#32
def W_RET_RA   : BitVec 32 := 0x00008067#32

abbrev IDX_SEG1      : Nat := 10
abbrev IDX_SEG2      : Nat := 28
abbrev IDX_SEG3      : Nat := 51
/-- Yukon X9 (packer pieces: iwantaname21, submission 733dc9e1): stage 3's dispatch runs in two pieces at
`base - 4 * 5649` (0x15ec) and `base - 4 * 4622` (0x25f8); `IDX_BLKHI` = `K4 + 60 + 2^62` names the setup words
at 0x1afc above them. -/
abbrev IDX_D1        : Nat := 4611686018427387645
abbrev IDX_D2        : Nat := 4611686018427388672
abbrev IDX_BLKHI     : Nat := 9223372036854775873
/-- Yukon X7 (packer pieces: iwantaname21, submission 733dc9e1): stage 4 and the jump to stage 5 sit at
`base - 4 * 5316` (0x1afc + 36 for base 0x6e30; Yukon X7b: stage 3's setup and loop come first, from
0x1afc); old packer word `k` is `K4 + k`, wrapped modulo 2^64.  The packer
jumps there from word `IDX_SEG4J`.  `IDX_QUADHI` = `IDX_QUAD + 2^62` names the quad routine above them. -/
abbrev K4            : Nat := 5
abbrev IDX_SEG4      : Nat := 74
abbrev IDX_SEG5      : Nat := 128
abbrev IDX_QUAD61    : Nat := 129
abbrev IDX_QUADHI    : Nat := 4611686018427387621
/-- Yukon X4b: `seg5` is a jump to its first piece at `base - 4 * 4743` (0x2414 for base 0x6e30: init, loop,
jump), which goes on to the second piece at `base - 4 * 4630` (0x25d8: last, call of `emit_var`, flush,
return).  The indices wrap modulo 2^64; `IDX_VARHI` = `IDX_VARABS + 2^62` names `emit_var` above them. -/
abbrev IDX_S5I       : Nat := 647
abbrev IDX_S5L       : Nat := 651
abbrev IDX_S5J       : Nat := 664
abbrev IDX_S5T       : Nat := 760
abbrev IDX_S5V       : Nat := 765
abbrev IDX_S5F       : Nat := 766
abbrev IDX_S5R       : Nat := 767
abbrev IDX_UNPACK    : Nat := 726
abbrev IDX_PACK_PATH : Nat := 734
/-- Yukon X4a: `seg6` sits at `base - 4 * 4664` (0x2550 for base 0x6e30), so `IDX_UNPACK` wraps modulo
2^64.  `IDX_PPJ` is its last word (the jump to `emit_pair`); `IDX_EMIT_HI` = `IDX_EMIT_PAIR + 2^62` names the
same address with an index above `IDX_PPJ`. -/
abbrev IDX_PPJ       : Nat := 759
abbrev IDX_EMIT_HI   : Nat := 4611686018427387613
abbrev IDX_EMIT_PAIR : Nat := 4611686018427387613
abbrev IDX_EMIT_VAR  : Nat := 4611686018427387620
/-- Yukon R-b (idea: iwantaname21, submission b2b61243): the packer sits at 0x19f8, so `muladd` (0x2de0) is above it; the jump
from the quad routine (below the packer) names it by `IDX_MULHI` = `IDX_MULABS + 2^62`. -/
abbrev IDX_MULHI     : Nat := 4611686018427389178
abbrev IDX_QUAD      : Nat := 4611686018427387621
/-- Yukon X3: the moved callees sit below the packer (at `base - 4 * 5681` = 0x156c for base 0x6e30); their
indices wrap modulo 2^64, so `base + 4 * IDX` is that address.  `emit_var` and `muladd` as wrapped indices. -/
abbrev IDX_VARABS    : Nat := 4611686018427388199
abbrev IDX_MULABS    : Nat := 1274
abbrev IDX_VARHI     : Nat := 4611686018427388199

def callAt (cur tgt : Nat) : BitVec 32 :=
  encJAL 31#5 (BitVec.ofNat 21 (4 * (tgt - cur)))

def jumpAt (cur tgt : Nat) : BitVec 32 :=
  encJAL 0#5 (BitVec.ofNat 21 (4 * (tgt - cur)))

def seg0_pre : List (BitVec 32) :=
  [0x00002737#32, 0xa2070713#32, 0x05000793#32, 0x00000813#32,
   0x00000893#32, 0x000012b7#32, 0x0602b503#32, 0x0682b583#32, 0x01b00613#32]

def seg0 : List (BitVec 32) :=
  seg0_pre ++ [callAt 9 IDX_EMIT_PAIR]

def seg1_init : List (BitVec 32) :=
  [0x000026b7#32, 0x00003e37#32, 0x0a0e0e13#32, 0x05070e93#32]

def seg1_body : List (BitVec 32) :=
  [0x0006b503#32, 0x0086b583#32, 0x0106b303#32, 0x0395d393#32, 0x00731313#32,
   0x0063e3b3#32, 0x007eb023#32, 0x00759593#32, 0x0075d593#32, 0x03900613#32]

def seg1_tail : List (BitVec 32) :=
  [0x02068693#32, 0x008e8e93#32, 0xfdc6e6e3#32]

def seg1 : List (BitVec 32) :=
  seg1_init ++ seg1_body ++ [callAt 24 IDX_EMIT_PAIR] ++ seg1_tail

def seg2_top : List (BitVec 32) :=
  [0x00001eb7#32, 0x090eb503#32, 0x098eb583#32, 0x0105d313#32,
   0x02673423#32, 0x03059593#32, 0x0305d593#32, 0x01000613#32]

def seg2_cinit : List (BitVec 32) :=
  [0x0a0e8e93#32, 0x040e8e13#32, 0x03070f13#32]

def seg2_cbody : List (BitVec 32) :=
  [0x000eb503#32, 0x008eb583#32, 0x0295d313#32, 0x006f3023#32,
   0x01759593#32, 0x0175d593#32, 0x02900613#32]

def seg2_ctail : List (BitVec 32) :=
  [0x010e8e93#32, 0x008f0f13#32, 0xfdceece3#32]

def seg2 : List (BitVec 32) :=
  seg2_top ++ [callAt 36 IDX_EMIT_PAIR] ++ seg2_cinit ++ seg2_cbody ++
    [callAt 47 IDX_EMIT_PAIR] ++ seg2_ctail

/-! ### Stage 3 [51..69): route dispatch, the route table pointer and the slot loop (Yukon R1) -/

def arg20 (m wh digOff : Nat) : BitVec 20 :=
  BitVec.ofNat 20
    (m + 1024 * (wh - 46) + 16384 * (digOff / 8 - 143))

def GoodArg (m wh k : Nat) : Prop :=
  let x : Word :=
    (((arg20 m wh (8 * (143 + k))).zeroExtend 32 <<< 12).signExtend 64)
  ((x >>> 12) &&& 1023#64) = BitVec.ofNat 64 m ∧
  ((x >>> 22) &&& 15#64) + 46#64 = BitVec.ofNat 64 wh ∧
  ((x >>> 23) &&& 504#64) + 1144#64 =
    BitVec.ofNat 64 (8 * (143 + k))

instance (m wh k : Nat) : Decidable (GoodArg m wh k) := by
  unfold GoodArg
  infer_instance

/-- Yukon R1: `x5 = 296; x5 = x6 * x5; x30 = 0xfdf000 + x5`, the first word of route `x6` in
`routeTab` (37 words a route). -/
def seg3_setup : List (BitVec 32) := [0x12800293#32, 0x025302b3#32, 0x00fdff37#32, 0x005f0f33#32]

/-- Yukon R1: the slot loop at word 64: `ld x10,0(x30); addi x30,x30,8; beq x10,x0,+12`, the call
of the operand decoder, `jal x0,-16`; a zero word ends the route. -/
def seg3_head : List (BitVec 32) := [encLD 10#5 30#5 0#12, encADDI 30#5 30#5 8#12, 0x00050663#32]
def seg3_loop : List (BitVec 32) := seg3_head ++ [callAt (K4 + 67) IDX_UNPACK, 0xff1ff06f#32]

/-- Yukon X9: the dispatch's two pieces (0x15ec, 0x25f8) and the packer's jump to the first. -/
def seg3_dispA : List (BitVec 32) := [0x000012b7#32, 0x0f02b303#32, 0x1002b383#32, 0x3c033313#32, 0x00134313#32]
def seg3_dispB : List (BitVec 32) := [0x1383b393#32, 0x0013c393#32, 0x00139393#32, 0x00736333#32]

def seg3dA : List (BitVec 32) := seg3_dispA ++ [jumpAt (IDX_D1 + 5) IDX_D2]
def seg3dB : List (BitVec 32) := seg3_dispB ++ [jumpAt (IDX_D2 + 4) IDX_BLKHI]

theorem seg3dA_eq : seg3dA = hlpDispA := by decide
theorem seg3dB_eq : seg3dB = hlpDispB := by decide

def seg3 : List (BitVec 32) := [jumpAt IDX_SEG3 IDX_D1]

/-- Yukon X7b: stage 3's setup and slot loop, moved ahead of stage 4 (0x1afc). -/
def seg3b : List (BitVec 32) := seg3_setup ++ seg3_loop

def seg4_zero_pre : List (BitVec 32) :=
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32]

def seg4_zero : List (BitVec 32) := seg4_zero_pre ++ CODE_zeroLoop

def hornerSteps (st : Nat) : List Nat → List (BitVec 32)
  | [] => []
  | r :: rs =>
    hornerSteps (st + 1) rs ++
      [encADDI 5#5 0#5 (BitVec.ofNat 12 r),
       W_MUL_11_5,
       encLD 5#5 14#5 (BitVec.ofNat 12 (8 * st)),
       W_ADD_11_5]

def hornerGroupCode (st cur : Nat) (rs : List Nat) : List (BitVec 32) :=
  let init := [encLD 11#5 14#5 (BitVec.ofNat 12 (8 * (st + rs.length - 1)))]
  let body := hornerSteps st rs.dropLast
  let mulIdx := cur + 1 + 4 * rs.dropLast.length + 2
  init ++ body ++ encLI31 10#5 rs.prod ++ [callAt mulIdx IDX_MULABS]

def quadPackAt (st : Nat) : Nat :=
  (smallRad.getD (st + 2) 0 - 1) / 2 + 2 ^ 7 * (smallRad.getD (st + 1) 0 - 8) +
    2 ^ 14 * smallRad.getD st 0 + 2 ^ 22 * smallRad.getD (st + 3) 0

def quadPack (q : Nat) : Nat := quadPackAt (143 + 4 * q)

def quadBody : List (BitVec 32) :=
  [0x01863583#32, 0x07f57393#32, 0x00139393#32, 0x00138393#32, 0x027585b3#32, 0x01063303#32, 0x006585b3#32,
   0x00755513#32, 0x07f57293#32, 0x00828293#32, 0x025585b3#32, 0x00863303#32, 0x006585b3#32, 0x025383b3#32,
   0x00755513#32, 0x0ff57293#32, 0x025585b3#32, 0x00063303#32, 0x006585b3#32, 0x025383b3#32,
   0x00855513#32, 0x02750533#32, 0xfe060613#32]

def quadCode : List (BitVec 32) := quadBody ++ [jumpAt (IDX_QUAD + 23) IDX_MULHI]

def quadCallCode (v cur : Nat) : List (BitVec 32) :=
  encLI31 10#5 v ++ [callAt (cur + 2) IDX_QUADHI]

def quad61Code : List (BitVec 32) :=
  [encADDI 10#5 10#5 0xfc3#12] ++ [jumpAt (IDX_QUAD61 + 1) IDX_QUADHI]

def quad61CallCode (v cur : Nat) : List (BitVec 32) :=
  [encLUI 10#5 (BitVec.ofNat 20 ((v + 61) / 4096))] ++ [callAt (cur + 1) IDX_QUAD61]

def pathQuadsMid : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => pathQuadsMid n ++ quad61CallCode (quadPack (7 - n)) (K4 + 80 + 2 * n)

def pathQuadsCode : List (BitVec 32) :=
  [encADDI 12#5 14#5 (BitVec.ofNat 12 1400)] ++
    quadCallCode (quadPack 8) (K4 + 77) ++
    pathQuadsMid 7 ++
    quadCallCode (quadPack 0) (K4 + 94)

def seg4_cinit : List (BitVec 32) :=
  [0x02100f13#32]

def seg4_ctail : List (BitVec 32) :=
  [0xffff0f13#32, 0xfe0f1ae3#32]

def seg4_chains : List (BitVec 32) :=
  seg4_cinit ++ quad61CallCode (quadPackAt 11) (K4 + 98) ++ seg4_ctail

def seg4_h1 : List (BitVec 32) := quadCallCode (quadPackAt 7) (K4 + 102)

def seg4_h0_pre : List (BitVec 32) :=
  [0x03073583#32, 0x1fe00293#32, 0x025585b3#32, 0x02873283#32, 0x005585b3#32,
   0x83853337#32, 0x02070393#32]

def seg4_h0_loop : List (BitVec 32) :=
  [0x00c35293#32, 0x00f2f293#32, 0x025585b3#32, 0x0003b283#32,
   0x005585b3#32, 0x00435313#32, 0xff838393#32, 0xfee3f2e3#32]

def seg4_h0_post : List (BitVec 32) :=
  encLI31 10#5 (smallRad.take 7).prod ++ [callAt (K4 + 122) IDX_MULABS]

def seg4_h0 : List (BitVec 32) := seg4_h0_pre ++ seg4_h0_loop ++ seg4_h0_post

def seg4 : List (BitVec 32) :=
  seg4_zero ++ pathQuadsCode ++ seg4_chains ++ seg4_h1 ++ seg4_h0

def seg5_init : List (BitVec 32) :=
  [0x00002637#32, 0x80060613#32, 0x000026b7#32, 0x92068693#32]

def seg5_loop : List (BitVec 32) :=
  [0x00063503#32, 0x00863303#32, 0x02031313#32, 0x00656533#32,
   0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32,
   0x00155813#32, 0xfff8c293#32, 0x00585833#32, 0x01060613#32, 0xfcd668e3#32]

def seg5_last : List (BitVec 32) :=
  [0x00063583#32, 0x00863303#32, 0x02031313#32, 0x0065e5b3#32, 0x03300613#32]

def seg5_flush : List (BitVec 32) := [0x0107b023#32]

def seg5 : List (BitVec 32) := [jumpAt IDX_SEG5 IDX_S5I]

/-- Yukon X4b: the two moved pieces of the last stage. -/
def seg5a : List (BitVec 32) := seg5_init ++ seg5_loop ++ [jumpAt IDX_S5J IDX_S5T]
def seg5b : List (BitVec 32) :=
  seg5_last ++ [callAt IDX_S5V IDX_VARHI] ++ seg5_flush ++ [W_RET_RA]

theorem seg5a_eq : seg5a = hlpSeg5a := by decide
theorem seg5b_eq : seg5b = hlpSeg5b := by decide

def unpackCode : List (BitVec 32) :=
  [0x01655593#32, 0x00f5f593#32, 0x02e58593#32,
   0x01755613#32, 0x1f867613#32, 0x47860613#32,
   0x00c55513#32, 0x3ff57513#32]

def hlp_pack_path : List (BitVec 32) :=
  [0x0006b303#32, 0x0086b383#32, 0x02068693#32, 0x02a3de33#32, 0x02a3feb3#32,
   0x020e9e93#32, 0x02035293#32, 0x005eeeb3#32, 0x02aed3b3#32, 0x02aefeb3#32,
   0x020e9e93#32, 0x02031293#32, 0x0202d293#32, 0x005eeeb3#32, 0x02aed2b3#32,
   0x02039393#32, 0x0053e533#32, 0x00be52b3#32, 0x00c70333#32, 0x00533023#32,
   0x00058613#32, 0x04000293#32, 0x40c282b3#32, 0x005e15b3#32, 0x0055d5b3#32]

def hlp_emit64 : List (BitVec 32) :=
  [0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32,
   0x00155813#32, 0xfff8c293#32, 0x00585833#32]

abbrev hlp_emit_var_hi : List (BitVec 32) := hlpEmitVarHi

abbrev hlp_emit_var_lo : List (BitVec 32) := hlpEmitVarLo

abbrev hlp_muladd_pre : List (BitVec 32) := hlpMuladdPre

abbrev hlp_muladd_loop : List (BitVec 32) := hlpMuladdLoop

def oldHelpers : List (BitVec 32) :=
  hlp_pack_path ++ [jumpAt IDX_PPJ IDX_EMIT_HI]

/-- Yukon X3: the callees moved to the conversion pad (`hlpPackTail`). -/
def packTail : List (BitVec 32) := hlp_emit64 ++ [jumpAt IDX_EMIT_VAR IDX_VARABS] ++ quadCode

theorem packTail_eq : packTail = hlpPackTail := by decide

def seg6 := unpackCode ++ oldHelpers

def packCodeImpl : List (BitVec 32) :=
  seg0 ++ seg1 ++ seg2 ++ seg3

theorem seg0_len : seg0.length = 10 := rfl
theorem seg1_len : seg1.length = 18 := rfl
theorem seg2_len : seg2.length = 23 := rfl

theorem hornerSteps_len (st : Nat) (rs : List Nat) :
    (hornerSteps st rs).length = 4 * rs.length := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih => simp [hornerSteps, ih]; omega

theorem hornerGroupCode_len (st cur : Nat) (rs : List Nat) (h : rs ≠ []) :
    (hornerGroupCode st cur rs).length = 4 * rs.length := by
  unfold hornerGroupCode encLI31
  simp only [List.length_append, List.length_cons, List.length_nil, hornerSteps_len,
    List.length_dropLast]
  have hpos : 1 ≤ rs.length := List.length_pos_iff.mpr h
  omega

theorem pathQuadsMid_len (n : Nat) : (pathQuadsMid n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : (quad61CallCode (quadPack (7 - n)) (K4 + 80 + 2 * n)).length = 2 := rfl
    simp only [pathQuadsMid, List.length_append, ih, h2]
    omega

theorem pathQuadsCode_len : pathQuadsCode.length = 21 := by
  have hq3 : (quadCallCode (quadPack 8) (K4 + 77)).length = 3 := rfl
  have hq0 : (quadCallCode (quadPack 0) (K4 + 94)).length = 3 := rfl
  simp only [pathQuadsCode, List.length_append, List.length_cons, List.length_nil,
    hq3, pathQuadsMid_len, hq0]

theorem seg4_len : seg4.length = 54 := by
  have h1 : seg4_h1.length = 3 := rfl
  have h0 : seg4_h0.length = 18 := rfl
  have hc : seg4_chains.length = 5 := rfl
  simp only [seg4, seg4_zero, seg4_zero_pre, CODE_zeroLoop, pathQuadsCode_len, hc, h1, h0,
    List.length_append, List.length_cons, List.length_nil]

/-- Yukon X4a: `seg6` is the moved block `hlpSeg6`. -/
theorem seg6_eq : seg6 = hlpSeg6 := by decide

/-- Yukon X7/X7b + P6c: stage 3's setup and loop, compacted stage 4, jump to stage 5 and `quad61`
are `hlpSeg45Core` (the first 66 words of `hlpSeg45`). -/
theorem seg45_eq : seg3b ++ seg4 ++ seg5 ++ quad61Code = hlpSeg45Core := by decide

theorem CodeAt.append_left {im : Image} {pc : Word} {a b : List (BitVec 32)}
    (h : CodeAt im pc (a ++ b)) : CodeAt im pc a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, (List.prefix_append a b).trans h4⟩
  simp only [List.length_append] at h3; omega

theorem CodeAt.append_right {im : Image} {pc : Word} {a b : List (BitVec 32)}
    (h : CodeAt im pc (a ++ b)) : CodeAt im (pc + BitVec.ofNat 64 (4 * a.length)) b := by
  have hsub := CodeAt.sub h a.length b.length (by simp)
  simpa [List.drop_left, List.take_length] using hsub

theorem CodeAt.of_eq_pc {im : Image} {pc₁ pc₂ : Word} {c : List (BitVec 32)}
    (h : CodeAt im pc₁ c) (heq : pc₁ = pc₂) : CodeAt im pc₂ c := heq ▸ h

theorem pc_add_off (base : Word) (a b : Nat) :
    base + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) =
      base + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega

theorem pc_add4 (base : Word) (a : Nat) :
    base + BitVec.ofNat 64 (4 * a) + 4#64 = base + BitVec.ofNat 64 (4 * (a + 1)) := by
  simpa [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl] using pc_add_off base a 1

private theorem extractLsb'_append_low {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : start + len ≤ n) :
    (a ++ b).extractLsb' start len = b.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have hlt : start + i < n := by omega
  simp [hlt]

private theorem extractLsb'_append_high {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : n ≤ start) :
    (a ++ b).extractLsb' start len = a.extractLsb' (start - n) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have hge : ¬ (start + i < n) := by omega
  have heq : start + i - n = start - n + i := by omega
  simp [hge, heq]

private theorem extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem decode_encADDI (rd rs1 : BitVec 5) (imm : BitVec 12) :
    decodeInstruction (encADDI rd rs1 imm) =
      some (.base (.ADDI (RiscvZkvm.Interpreter.regOfBits rd)
        (RiscvZkvm.Interpreter.regOfBits rs1) imm)) := by
  unfold decodeInstruction encADDI RiscvZkvm.Interpreter.decode RiscvZkvm.Interpreter.immI
  have h0 : ((imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7).extractLsb' 0 7) = 0x13#7 := by
    rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]
  have h7 : ((imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7).extractLsb' 7 5) = rd := by
    rw [extractLsb'_append_high _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 0 5 (by decide), extractLsb'_self]
  have h12 : ((imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7).extractLsb' 12 3) = 0#3 := by
    rw [extractLsb'_append_high _ _ 12 3 (by decide),
      extractLsb'_append_high _ _ 5 3 (by decide),
      extractLsb'_append_low _ _ 0 3 (by decide), extractLsb'_self]
  have h15 : ((imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7).extractLsb' 15 5) = rs1 := by
    rw [extractLsb'_append_high _ _ 15 5 (by decide),
      extractLsb'_append_high _ _ 8 5 (by decide),
      extractLsb'_append_high _ _ 3 5 (by decide),
      extractLsb'_append_low _ _ 0 5 (by decide), extractLsb'_self]
  have h20 : ((imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7).extractLsb' 20 12) = imm := by
    rw [extractLsb'_append_high _ _ 20 12 (by decide),
      extractLsb'_append_high _ _ 13 12 (by decide),
      extractLsb'_append_high _ _ 8 12 (by decide),
      extractLsb'_append_high _ _ 5 12 (by decide), extractLsb'_self]
  simp only [h0, h7, h12, h15, h20]
  rfl

theorem decode_encLD (rd rs1 : BitVec 5) (imm : BitVec 12) :
    decodeInstruction (encLD rd rs1 imm) =
      some (.base (.LD (RiscvZkvm.Interpreter.regOfBits rd)
        (RiscvZkvm.Interpreter.regOfBits rs1) imm)) := by
  unfold decodeInstruction encLD RiscvZkvm.Interpreter.decode RiscvZkvm.Interpreter.immI
  have h0 : ((imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7).extractLsb' 0 7) = 0x03#7 := by
    rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]
  have h7 : ((imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7).extractLsb' 7 5) = rd := by
    rw [extractLsb'_append_high _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 0 5 (by decide), extractLsb'_self]
  have h12 : ((imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7).extractLsb' 12 3) = 3#3 := by
    rw [extractLsb'_append_high _ _ 12 3 (by decide),
      extractLsb'_append_high _ _ 5 3 (by decide),
      extractLsb'_append_low _ _ 0 3 (by decide), extractLsb'_self]
  have h15 : ((imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7).extractLsb' 15 5) = rs1 := by
    rw [extractLsb'_append_high _ _ 15 5 (by decide),
      extractLsb'_append_high _ _ 8 5 (by decide),
      extractLsb'_append_high _ _ 3 5 (by decide),
      extractLsb'_append_low _ _ 0 5 (by decide), extractLsb'_self]
  have h20 : ((imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7).extractLsb' 20 12) = imm := by
    rw [extractLsb'_append_high _ _ 20 12 (by decide),
      extractLsb'_append_high _ _ 13 12 (by decide),
      extractLsb'_append_high _ _ 8 12 (by decide),
      extractLsb'_append_high _ _ 5 12 (by decide), extractLsb'_self]
  simp only [h0, h7, h12, h15, h20]
  rfl

theorem decode_encLUI (rd : BitVec 5) (imm20 : BitVec 20) :
    decodeInstruction (encLUI rd imm20) =
      some (.base (.LUI (RiscvZkvm.Interpreter.regOfBits rd) imm20)) := by
  unfold decodeInstruction encLUI RiscvZkvm.Interpreter.decode RiscvZkvm.Interpreter.immU
  have h0 : ((imm20 ++ rd ++ 0x37#7).extractLsb' 0 7) = 0x37#7 := by
    rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]
  have h7 : ((imm20 ++ rd ++ 0x37#7).extractLsb' 7 5) = rd := by
    rw [extractLsb'_append_high _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 0 5 (by decide), extractLsb'_self]
  have h12 : ((imm20 ++ rd ++ 0x37#7).extractLsb' 12 20) = imm20 := by
    rw [extractLsb'_append_high _ _ 12 20 (by decide),
      extractLsb'_append_high _ _ 5 20 (by decide), extractLsb'_self]
  simp only [h0, h7, h12]
  rfl

theorem decode_encJAL (rd : BitVec 5) (imm : BitVec 21) (heven : imm.getLsbD 0 = false) :
    decodeInstruction (encJAL rd imm) =
      some (.base (.JAL (RiscvZkvm.Interpreter.regOfBits rd) imm)) := by
  unfold decodeInstruction encJAL RiscvZkvm.Interpreter.decode RiscvZkvm.Interpreter.immJ
  set a := imm.extractLsb' 20 1
  set b := imm.extractLsb' 1 10
  set c := imm.extractLsb' 11 1
  set d := imm.extractLsb' 12 8
  have h0 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 0 7) = 0x6f#7 := by
    rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]
  have h7 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 7 5) = rd := by
    rw [extractLsb'_append_high _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 0 5 (by decide), extractLsb'_self]
  have h12 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 12 8) = d := by
    rw [extractLsb'_append_high _ _ 12 8 (by decide),
      extractLsb'_append_high _ _ 5 8 (by decide),
      extractLsb'_append_low _ _ 0 8 (by decide), extractLsb'_self]
  have h20 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 20 1) = c := by
    rw [extractLsb'_append_high _ _ 20 1 (by decide),
      extractLsb'_append_high _ _ 13 1 (by decide),
      extractLsb'_append_high _ _ 8 1 (by decide),
      extractLsb'_append_low _ _ 0 1 (by decide), extractLsb'_self]
  have h21 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 21 10) = b := by
    rw [extractLsb'_append_high _ _ 21 10 (by decide),
      extractLsb'_append_high _ _ 14 10 (by decide),
      extractLsb'_append_high _ _ 9 10 (by decide),
      extractLsb'_append_high _ _ 1 10 (by decide),
      extractLsb'_append_low _ _ 0 10 (by decide), extractLsb'_self]
  have h31 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 31 1) = a := by
    rw [extractLsb'_append_high _ _ 31 1 (by decide),
      extractLsb'_append_high _ _ 24 1 (by decide),
      extractLsb'_append_high _ _ 19 1 (by decide),
      extractLsb'_append_high _ _ 11 1 (by decide),
      extractLsb'_append_high _ _ 10 1 (by decide), extractLsb'_self]
  have himm : a ++ d ++ c ++ b ++ 0#1 = imm := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, a, b, c, d, BitVec.getLsbD_extractLsb']
    by_cases h0i : i = 0
    · subst h0i
      have hget : imm[0] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact heven
      simp [hget]
    · by_cases h11 : i < 11
      · have h1 : ¬ i < 1 := by omega
        have h2 : i - 1 < 10 := by omega
        simp [h1, h2, show 1 + (i - 1) = i by omega]
      · by_cases h12i : i = 11
        · subst h12i; simp
        · by_cases h20i : i < 20
          · have h1 : ¬ i < 1 := by omega
            have h2 : ¬ i - 1 < 10 := by omega
            have h3 : ¬ i - 1 - 10 < 1 := by omega
            have h4 : i - 1 - 10 - 1 < 8 := by omega
            simp [h1, h2, h3, h4, show 12 + (i - 1 - 10 - 1) = i by omega]
          · have hi20 : i = 20 := by omega
            subst hi20; simp
  simp only [h0, h7, h12, h20, h21, h31, himm]
  rfl

theorem decode_mul_11_5 : decodeInstruction W_MUL_11_5 = some (.base (.MUL .x11 .x11 .x5)) := rfl
theorem decode_add_11_5 : decodeInstruction W_ADD_11_5 = some (.base (.ADD .x11 .x11 .x5)) := rfl
theorem decode_ret_t6   : decodeInstruction W_RET_T6   = some (.base (.JALR .x0 .x31 0#12)) := rfl

theorem signExtend12_ofNat_lt {n : Nat} (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  unfold signExtend12
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
  by_cases h12 : i < 12
  · simp [h12]
  · simp only [h12, decide_false, Bool.false_and]
    have hmsb : (BitVec.ofNat 12 n).msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 12)]
      exact decide_eq_false (by omega)
    have htb : n.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : n < 2 ^ 11)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ i)))
    simp [hmsb, htb]

theorem signExtend21_ofNat_lt {n : Nat} (hn : n < 2 ^ 20) :
    signExtend21 (BitVec.ofNat 21 n) = BitVec.ofNat 64 n := by
  unfold signExtend21
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
  by_cases h21 : i < 21
  · simp [h21]
  · simp only [h21, decide_false, Bool.false_and]
    have hmsb : (BitVec.ofNat 21 n).msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 21)]
      exact decide_eq_false (by omega)
    have htb : n.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hmsb, htb]

theorem signExtend21_ofNat_sub {n : Nat} (hn : 0 < n) (hlt : n < 2 ^ 20) :
    signExtend21 (BitVec.ofNat 21 (2 ^ 21 - n)) = BitVec.ofNat 64 (2 ^ 64 - n) := by
  unfold signExtend21
  have hmsb : (BitVec.ofNat 21 (2 ^ 21 - n)).msb = true := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 21 - n < 2 ^ 21)]
    exact decide_eq_true (by omega)
  rw [BitVec.signExtend_eq_not_setWidth_not_of_msb_true hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ 21 - n < 2 ^ 21),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  omega

/-- Yukon X3: a 21-bit offset that wraps (a backward jump written as a huge forward one). -/
theorem signExtend21_ofNat_lim {n : Nat}
    (h : n < 2 ^ 20 ∨ (18446744073708503041 ≤ n ∧ n < 18446744073709551616)) :
    signExtend21 (BitVec.ofNat 21 n) = BitVec.ofNat 64 n := by
  rcases h with h | ⟨h1, h2⟩
  · exact signExtend21_ofNat_lt h
  · have p21 : (2 : Nat) ^ 21 = 2097152 := by norm_num
    have p20 : (2 : Nat) ^ 20 = 1048576 := by norm_num
    have p64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    have e : BitVec.ofNat 21 n = BitVec.ofNat 21 (2 ^ 21 - (18446744073709551616 - n)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, p21]
      omega
    have hn : 0 < 18446744073709551616 - n := by omega
    have hl : 18446744073709551616 - n < 2 ^ 20 := by rw [p20]; omega
    rw [e, signExtend21_ofNat_sub hn hl, p64]
    congr 1
    omega

theorem step_addi {im : Image} {pc : Word} {rd rs1 : BitVec 5} {imm : BitVec 12}
    (hc : CodeAt im pc [encADDI rd rs1 imm]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1
      ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd)
        (s.getReg (RiscvZkvm.Interpreter.regOfBits rs1) + signExtend12 imm)).setPC (pc + 4#64)) := by
  have hf : fetch im s = some (.base (.ADDI (RiscvZkvm.Interpreter.regOfBits rd)
      (RiscvZkvm.Interpreter.regOfBits rs1) imm)) := by
    rw [hc.fetch s hpc, decode_encADDI]
  have hs : ordinaryStep s (.base (.ADDI (RiscvZkvm.Interpreter.regOfBits rd)
      (RiscvZkvm.Interpreter.regOfBits rs1) imm)) =
      some ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd)
        (s.getReg (RiscvZkvm.Interpreter.regOfBits rs1) + signExtend12 imm)).setPC (pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem step_ld {im : Image} {pc : Word} {rd rs1 : BitVec 5} {imm : BitVec 12}
    (hc : CodeAt im pc [encLD rd rs1 imm]) (s : MachineState) (hpc : s.pc = pc)
    (hv : accessValid (s.getReg (RiscvZkvm.Interpreter.regOfBits rs1) + signExtend12 imm) 8 = true) :
    Steps im s 1 1
      ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd)
        (s.getMem (s.getReg (RiscvZkvm.Interpreter.regOfBits rs1) + signExtend12 imm))).setPC (pc + 4#64)) := by
  have hf : fetch im s = some (.base (.LD (RiscvZkvm.Interpreter.regOfBits rd)
      (RiscvZkvm.Interpreter.regOfBits rs1) imm)) := by
    rw [hc.fetch s hpc, decode_encLD]
  have hs : ordinaryStep s (.base (.LD (RiscvZkvm.Interpreter.regOfBits rd)
      (RiscvZkvm.Interpreter.regOfBits rs1) imm)) =
      some ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd)
        (s.getMem (s.getReg (RiscvZkvm.Interpreter.regOfBits rs1) + signExtend12 imm))).setPC (pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem step_lui {im : Image} {pc : Word} {rd : BitVec 5} {imm20 : BitVec 20}
    (hc : CodeAt im pc [encLUI rd imm20]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1
      ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd)
        ((imm20.zeroExtend 32 <<< 12).signExtend 64)).setPC (pc + 4#64)) := by
  have hf : fetch im s = some (.base (.LUI (RiscvZkvm.Interpreter.regOfBits rd) imm20)) := by
    rw [hc.fetch s hpc, decode_encLUI]
  have hs : ordinaryStep s (.base (.LUI (RiscvZkvm.Interpreter.regOfBits rd) imm20)) =
      some ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd)
        ((imm20.zeroExtend 32 <<< 12).signExtend 64)).setPC (pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem step_mul_11_5 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_MUL_11_5]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 4 ((s.setReg .x11 (s.getReg .x11 * s.getReg .x5)).setPC (pc + 4#64)) := by
  have hf : fetch im s = some (.base (.MUL .x11 .x11 .x5)) := by
    rw [hc.fetch s hpc, decode_mul_11_5]
  have hs : ordinaryStep s (.base (.MUL .x11 .x11 .x5)) =
      some ((s.setReg .x11 (s.getReg .x11 * s.getReg .x5)).setPC (pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem step_add_11_5 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_ADD_11_5]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 ((s.setReg .x11 (s.getReg .x11 + s.getReg .x5)).setPC (pc + 4#64)) := by
  have hf : fetch im s = some (.base (.ADD .x11 .x11 .x5)) := by
    rw [hc.fetch s hpc, decode_add_11_5]
  have hs : ordinaryStep s (.base (.ADD .x11 .x11 .x5)) =
      some ((s.setReg .x11 (s.getReg .x11 + s.getReg .x5)).setPC (pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc]
  exact Steps.step hf hs (Steps.refl _)

theorem step_callAt {im : Image} {base : Word} {cur tgt : Nat}
    (hcur : cur < tgt)
    (hlim : 4 * (tgt - cur) < 2 ^ 20 ∨ (18446744073708503041 ≤ 4 * (tgt - cur) ∧ 4 * (tgt - cur) < 18446744073709551616))
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [callAt cur tgt])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1
      ((s.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
        (base + BitVec.ofNat 64 (4 * tgt))) := by
  have heven : (BitVec.ofNat 21 (4 * (tgt - cur))).getLsbD 0 = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
  have hf : fetch im s = some (.base (.JAL .x31 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
    rw [hc.fetch s hpc]; exact decode_encJAL 31#5 _ heven
  have hs : ordinaryStep s (.base (.JAL .x31 (BitVec.ofNat 21 (4 * (tgt - cur))))) =
      some ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  have h1 : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [hpc]; exact pc_add4 base cur
  have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))) =
      base + BitVec.ofNat 64 (4 * tgt) := by
    rw [hpc, signExtend21_ofNat_lim hlim, pc_add_off]
    congr 2; omega
  rw [h1, h2] at hs
  exact Steps.step hf hs (Steps.refl _)

theorem step_jumpAt {im : Image} {base : Word} {cur tgt : Nat}
    (hcur : cur < tgt)
    (hlim : 4 * (tgt - cur) < 2 ^ 20 ∨ (18446744073708503041 ≤ 4 * (tgt - cur) ∧ 4 * (tgt - cur) < 18446744073709551616))
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [jumpAt cur tgt])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1 (s.setPC (base + BitVec.ofNat 64 (4 * tgt))) := by
  have heven : (BitVec.ofNat 21 (4 * (tgt - cur))).getLsbD 0 = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
  have hf : fetch im s = some (.base (.JAL .x0 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
    rw [hc.fetch s hpc]; exact decode_encJAL 0#5 _ heven
  have hst := Steps.of_j hf
  have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))) =
      base + BitVec.ofNat 64 (4 * tgt) := by
    rw [hpc, signExtend21_ofNat_lim hlim, pc_add_off]
    congr 2; omega
  rwa [h2] at hst

theorem step_ret_t6 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_RET_T6]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [hc.fetch s hpc, decode_ret_t6]
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) =
      some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem step_li31 {im : Image} {pc : Word} {rd : BitVec 5} (hrd : RiscvZkvm.Interpreter.regOfBits rd ≠ .x0)
    {val : Nat} (hval : val < 2 ^ 30)
    (hc : CodeAt im pc (encLI31 rd val)) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 2 2
      ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd) (BitVec.ofNat 64 val)).setPC (pc + 8#64)) := by
  unfold encLI31 at hc
  set hi := (val + 2048) / 4096
  set lo := BitVec.ofNat 12 (val % 4096)
  have h1 : CodeAt im pc [encLUI rd (BitVec.ofNat 20 hi)] :=
    CodeAt.append_left (b := [encADDI rd rd lo]) hc
  have h2 : CodeAt im (pc + 4#64) [encADDI rd rd lo] := by
    simpa using CodeAt.append_right (a := [encLUI rd (BitVec.ofNat 20 hi)]) hc
  have s1 := step_lui h1 s hpc
  set u := (s.setReg (RiscvZkvm.Interpreter.regOfBits rd)
    (((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).signExtend 64)).setPC (pc + 4#64)
  have s2 := step_addi h2 u rfl
  have hcomb : (((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).signExtend 64) + signExtend12 lo =
      BitVec.ofNat 64 val := by
    have hhi_lt : hi < 2 ^ 19 := by omega
    have hhi32 : ((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12) = BitVec.ofNat 32 (hi * 4096) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : hi < 2 ^ 20), Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : hi * 2 ^ 12 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : hi * 4096 < 2 ^ 32)]
      omega
    have hhi64 : (((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).signExtend 64) =
        BitVec.ofNat 64 (hi * 4096) := by
      rw [hhi32]
      apply BitVec.eq_of_getLsbD_eq; intro i hi64
      simp only [BitVec.getLsbD_signExtend, hi64, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
      by_cases h32 : i < 32
      · simp [h32]
      · have hmsb : (BitVec.ofNat 32 (hi * 4096)).msb = false := by
          rw [BitVec.msb_eq_decide]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hi * 4096 < 2 ^ 32)]
          exact decide_eq_false (by omega)
        have htb : (hi * 4096).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : hi * 4096 < 2 ^ 31)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 31 ≤ i)))
        simp [h32, hmsb, htb]
    rw [hhi64]
    by_cases hlo : val % 4096 < 2048
    · have hhi_eq : hi = val / 4096 := by omega
      rw [signExtend12_ofNat_lt hlo, bv_ofNat_add, hhi_eq]
      congr 1; omega
    · have hhi_eq : hi = val / 4096 + 1 := by omega
      have hmod : val % 4096 < 4096 := Nat.mod_lt _ (by decide)
      have hmsb : lo.msb = true := by
        rw [BitVec.msb_eq_decide]
        simp only [lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod]
        exact decide_eq_true (by omega)
      have hse : (signExtend12 lo).toNat = 2 ^ 64 - (4096 - val % 4096) := by
        unfold signExtend12
        rw [BitVec.toNat_signExtend, hmsb]
        simp only [↓reduceIte, BitVec.toNat_setWidth, lo, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hmod, Nat.mod_eq_of_lt (by omega : val % 4096 < 2 ^ 64)]
        omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : hi * 4096 < 2 ^ 64),
        hse, bv_ofNat_toNat_of_lt (by omega : val < 2 ^ 64)]
      omega
  have heq : (u.setReg (RiscvZkvm.Interpreter.regOfBits rd)
      (u.getReg (RiscvZkvm.Interpreter.regOfBits rd) + signExtend12 lo)).setPC (pc + 4#64 + 4#64) =
      (s.setReg (RiscvZkvm.Interpreter.regOfBits rd) (BitVec.ofNat 64 val)).setPC (pc + 8#64) := by
    have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
    have huget : u.getReg (RiscvZkvm.Interpreter.regOfBits rd) =
        ((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).signExtend 64 := by
      simp only [u, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]
    simp only [u, hpc8, huget, hcomb]
    cases hreg : RiscvZkvm.Interpreter.regOfBits rd <;>
      (simp only [MachineState.setPC, MachineState.setReg]; try contradiction) <;>
      (congr 1; funext r; split_ifs <;> rfl)
  rw [heq] at s2
  exact s1.trans s2

structure BitBuf (s : MachineState) (P N : Nat) : Prop where
  lt    : N < 2 ^ P
  bound : P ≤ 22032
  dst   : s.getReg .x15 = BitVec.ofNat 64 (80 + 8 * (P / 64))
  acc   : s.getReg .x16 = BitVec.ofNat 64 (N / 2 ^ (64 * (P / 64)))
  bc    : s.getReg .x17 = BitVec.ofNat 64 (P % 64)
  words : ∀ w < P / 64, s.getMem (BitVec.ofNat 64 (80 + 8 * w)) = BitVec.ofNat 64 (N / 2 ^ (64 * w))

theorem BitBuf.acc_lt {s : MachineState} {P N : Nat} (h : BitBuf s P N) :
    N / 2 ^ (64 * (P / 64)) < 2 ^ (P % 64) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show 64 * (P / 64) + P % 64 = P by omega]
  exact h.lt

theorem BitBuf.of_frame {s t : MachineState} {P N : Nat} {rs : List (Nat × Nat)}
    (h : BitBuf s P N)
    (h15 : t.getReg .x15 = s.getReg .x15)
    (h16 : t.getReg .x16 = s.getReg .x16)
    (h17 : t.getReg .x17 = s.getReg .x17)
    (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 2840 ≤ r.1 ∨ r.2 ≤ 80) : BitBuf t P N where
  lt := h.lt
  bound := h.bound
  dst := h15.trans h.dst
  acc := h16.trans h.acc
  bc := h17.trans h.bc
  words w hw := by
    have hlt : 80 + 8 * w < 2840 := by have := h.bound; omega
    have hwa : (BitVec.ofNat 64 (80 + 8 * w)).toNat = 80 + 8 * w := bv_ofNat_toNat_of_lt (by omega)
    rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (rw [hwa]; omega))]
    exact h.words w hw

theorem append_lt {P W N v : Nat} (hN : N < 2 ^ P) (hv : v < 2 ^ W) :
    N + v * 2 ^ P < 2 ^ (P + W) := by
  rw [pow_add]
  have h1 : (v + 1) * 2 ^ P ≤ 2 ^ W * 2 ^ P := Nat.mul_le_mul_right _ hv
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [Nat.mul_comm (2 ^ P) (2 ^ W)]
  omega

theorem testBit_append {P N v k : Nat} (hN : N < 2 ^ P) :
    (N + v * 2 ^ P).testBit k = if k < P then N.testBit k else v.testBit (k - P) := by
  rw [← nat_lor_eq_add_of_shift hN, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < P
  · have hge : ¬ (P ≤ k) := by omega
    simp [hk, hge]
  · have hge : P ≤ k := by omega
    have hN0 : N.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) hge))
    simp [hk, hge, hN0]

theorem word_below_append {P N v w : Nat} (hw : w < P / 64) :
    BitVec.ofNat 64 ((N + v * 2 ^ P) / 2 ^ (64 * w)) = BitVec.ofNat 64 (N / 2 ^ (64 * w)) := by
  have hd : P = 64 * w + (64 + (P - 64 * (w + 1))) := by omega
  have hpow : 2 ^ P = (2 ^ (P - 64 * (w + 1)) * 2 ^ 64) * 2 ^ (64 * w) := by
    conv_lhs => rw [hd, pow_add, pow_add]
    ring
  rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show v * (2 ^ (P - 64 * (w + 1)) * 2 ^ 64) = (v * 2 ^ (P - 64 * (w + 1))) * 2 ^ 64 by ring,
    Nat.add_mul_mod_self_right]

theorem word_cur_append {P N v : Nat} (hN : N < 2 ^ P) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 (N / 2 ^ (64 * (P / 64))) ||| (BitVec.ofNat 64 v <<< (P % 64)) =
      BitVec.ofNat 64 ((N + v * 2 ^ P) / 2 ^ (64 * (P / 64))) := by
  set q := P / 64
  set bc := P % 64
  have hbc : bc < 64 := Nat.mod_lt _ (by decide)
  have hacc : N / 2 ^ (64 * q) < 2 ^ bc := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add, show 64 * q + bc = P by omega]; exact hN
  have hpow : 2 ^ P = 2 ^ bc * 2 ^ (64 * q) := by
    rw [← pow_add, show bc + 64 * q = P by omega]
  have hdiv : (N + v * 2 ^ P) / 2 ^ (64 * q) = N / 2 ^ (64 * q) + v * 2 ^ bc := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
  rw [hdiv]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - bc) * 2 ^ bc := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (lt_trans hacc (Nat.pow_lt_pow_right (by decide) hbc)),
    bv_ofNat_toNat_of_lt hv, Nat.shiftLeft_eq, h64, Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift hacc, BitVec.toNat_ofNat]
  have hvsplit : v = v % 2 ^ (64 - bc) + v / 2 ^ (64 - bc) * 2 ^ (64 - bc) := by
    have := (Nat.mod_add_div v (2 ^ (64 - bc))).symm; rw [Nat.mul_comm] at this; exact this
  conv_rhs => rw [hvsplit]
  have hrew : N / 2 ^ (64 * q) + (v % 2 ^ (64 - bc) + v / 2 ^ (64 - bc) * 2 ^ (64 - bc)) * 2 ^ bc =
      (N / 2 ^ (64 * q) + v % 2 ^ (64 - bc) * 2 ^ bc) + v / 2 ^ (64 - bc) * 2 ^ 64 := by
    rw [h64]; ring
  rw [hrew, Nat.add_mul_mod_self_right]
  symm
  exact Nat.mod_eq_of_lt (by
    have hlt1 : v % 2 ^ (64 - bc) + 1 ≤ 2 ^ (64 - bc) := Nat.mod_lt _ (by positivity)
    have hlt2 : (v % 2 ^ (64 - bc) + 1) * 2 ^ bc ≤ 2 ^ (64 - bc) * 2 ^ bc := Nat.mul_le_mul_right _ hlt1
    rw [Nat.add_mul, Nat.one_mul, ← h64] at hlt2
    linarith)

theorem acc_next_append {P N v : Nat} (hN : N < 2 ^ P) :
    (N + v * 2 ^ P) / 2 ^ (64 * (P / 64 + 1)) = v / 2 ^ (64 - P % 64) := by
  set q := P / 64
  set bc := P % 64
  have hbc : bc < 64 := Nat.mod_lt _ (by decide)
  have hacc : N / 2 ^ (64 * q) < 2 ^ bc := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add, show 64 * q + bc = P by omega]; exact hN
  have hpow : 2 ^ P = 2 ^ bc * 2 ^ (64 * q) := by
    rw [← pow_add, show bc + 64 * q = P by omega]
  have h64 : 2 ^ (64 * (q + 1)) = 2 ^ (64 * q) * (2 ^ bc * 2 ^ (64 - bc)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h64, ← Nat.div_div_eq_div_mul, hpow, ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ (by positivity), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hacc, Nat.zero_add]

theorem bv_xori_neg1_mod64 (bc : Nat) (hbc : bc < 64) :
    (BitVec.ofNat 64 bc ^^^ 0xffffffffffffffff#64).toNat % 64 = 63 - bc := by
  have hnot : BitVec.ofNat 64 bc ^^^ 0xffffffffffffffff#64 = ~~~ (BitVec.ofNat 64 bc) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_not,
      show (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 from rfl,
      BitVec.getLsbD_allOnes, decide_eq_true hi, Bool.true_and, Bool.xor_true]
  rw [hnot]
  have hsum : (~~~ (BitVec.ofNat 64 bc)).toNat = 2 ^ 64 - 1 - bc := by
    have h := BitVec.toNat_not (x := BitVec.ofNat 64 bc)
    rw [bv_ofNat_toNat_of_lt (by omega : bc < 2 ^ 64)] at h
    exact h
  rw [hsum]; omega

shrincs_block symUnpack := symRun {} unpackCode 0x1000#64 16

private theorem indepUnpack :
    allPcIndep unpackCode = true := rfl

private theorem presUnpack :
    regFilePreserved [.x10, .x11, .x12]
      symUnpack.res.st.regs = true := rfl

theorem unpack_run {im : Image} {base : Word}
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_UNPACK))
      unpackCode)
    (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_UNPACK))
    (m wh k : Nat)
    (hx10 : s.getReg .x10 =
      (((arg20 m wh (8 * (143 + k))).zeroExtend 32 <<< 12).signExtend 64))
    (hg : GoodArg m wh k) :
    ∃ t, Steps im s 8 8 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PATH) ∧
      t.getReg .x10 = BitVec.ofNat 64 m ∧
      t.getReg .x11 = BitVec.ofNat 64 wh ∧
      t.getReg .x12 = BitVec.ofNat 64 (8 * (143 + k)) ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : symUnpack.res.obligs s := by
    simp [Result.obligs, symUnpack.res, Oblig.all]
  have hst := symRun_reloc symUnpack indepUnpack hc s hpc hobl
  set t := symUnpack.res.st.toState s
    (symUnpack.res.pc.eval s +
      ((base + BitVec.ofNat 64 (4 * IDX_UNPACK)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x10, .x11, .x12] s t :=
    SymState.regsPreserved presUnpack s _
  have hmem : ∀ a, t.getMem a = s.getMem a :=
    SymState.memEq_of_nil rfl s _
  simp only [GoodArg] at hg
  obtain ⟨hm, hwh, hdig⟩ := hg
  refine ⟨t,
    Steps.of_eq hst (by simp [symUnpack.res]) (by simp [symUnpack.res]),
    ?_, ?_, ?_, ?_, hreg, hmem⟩
  · simp only [ht, SymState.toState_pc, symUnpack.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_UNPACK))
      _ _ (by decide)
  · simp only [ht, SymState.toState_getReg, symUnpack.res,
      RegFile.get, E.eval, BinOp.eval, hx10]
    exact hm
  · simp only [ht, SymState.toState_getReg, symUnpack.res,
      RegFile.get, E.eval, BinOp.eval, hx10]
    exact hwh
  · simp only [ht, SymState.toState_getReg, symUnpack.res,
      RegFile.get, E.eval, BinOp.eval, hx10]
    exact hdig

shrincs_block symEmit64 := symRun {} hlp_emit64 0x1000#64 16
private theorem indepEmit64 : allPcIndep hlp_emit64 = true := rfl
private theorem presEmit64 : regFilePreserved [.x5, .x15, .x16] symEmit64.res.st.regs = true := rfl

theorem emit64_run {im : Image} {pc : Word} (hc : CodeAt im pc hlp_emit64)
    (s : MachineState) (hpc : s.pc = pc)
    (P N : Nat) (hbuf : BitBuf s P N) (hP : P + 64 ≤ 22032) (v : Word) (hx10 : s.getReg .x10 = v) :
    ∃ t, Steps im s 7 7 t ∧
      t.pc = pc + 28#64 ∧
      RegsPreserved [.x5, .x15, .x16] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + 64) (N + v.toNat * 2 ^ P) := by
  have hq_le : P / 64 ≤ 343 := by omega
  have hdst_lt : 80 + 8 * (P / 64) < 2832 := by omega
  have hdst_toNat : (BitVec.ofNat 64 (80 + 8 * (P / 64))).toNat = 80 + 8 * (P / 64) :=
    bv_ofNat_toNat_of_lt (by omega)
  have hobl : symEmit64.res.obligs s := by
    simp only [Result.obligs, symEmit64.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hbuf.dst,
      BitVec.add_zero, and_true]
    exact accessValid_of_nat _ 8 (by rw [hdst_toNat]; unfold MEMORY_BYTES; omega)
      (by rw [hdst_toNat]; omega)
  have hst := symRun_reloc symEmit64 indepEmit64 hc s hpc hobl
  set t := symEmit64.res.st.toState s (symEmit64.res.pc.eval s + (pc - 0x1000#64)) with ht
  have hbc : P % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbc_toNat : (BitVec.ofNat 64 (P % 64)).toNat = P % 64 := bv_ofNat_toNat_of_lt (by omega)
  have hreg : RegsPreserved [.x5, .x15, .x16] s t := SymState.regsPreserved presEmit64 s _
  have hmem : MemEqOutside [(80, 80 + S_BYTES)] s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (80, 80 + S_BYTES) (by simp)
    simp only [symEmit64.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, hbuf.dst, BitVec.add_zero, hdst_toNat] at this
    unfold S_BYTES at h0; omega
  have hv_ofNat : BitVec.ofNat 64 v.toNat = v := by simp
  refine ⟨t, Steps.of_eq hst (by simp [symEmit64.res]) (by simp [symEmit64.res]),
    by simp only [ht, SymState.toState_pc, symEmit64.res, E.eval]; exact bv_reloc_eq pc _ _ rfl,
    hreg, hmem, ?_⟩
  refine ⟨append_lt hbuf.lt v.isLt, hP, ?_, ?_, ?_, ?_⟩
  · simp only [ht, SymState.toState_getReg, symEmit64.res, RegFile.get, E.eval, BinOp.eval, hbuf.dst]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    congr 1; omega
  · simp only [ht, SymState.toState_getReg, symEmit64.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hbuf.bc]
    rw [bv_xori_neg1_mod64 (P % 64) hbc, show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (P + 64) / 64 = P / 64 + 1 by omega, acc_next_append hbuf.lt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← pow_add, show 1 + (63 - P % 64) = 64 - P % 64 by omega,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]
  · rw [hreg .x17 (by decide), hbuf.bc]; congr 1; omega
  · intro w hw
    have hq1 : (P + 64) / 64 = P / 64 + 1 := by omega
    rw [hq1] at hw
    by_cases hweq : w = P / 64
    · subst hweq
      simp only [ht, SymState.toState_getMem, symEmit64.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hbuf.dst, hbuf.acc, hbuf.bc, hx10, BitVec.add_zero, ↓reduceIte,
        hbc_toNat, Nat.mod_eq_of_lt hbc]
      simpa [hv_ofNat] using word_cur_append hbuf.lt v.isLt
    · have hwlt : w < P / 64 := by omega
      have hne : BitVec.ofNat 64 (80 + 8 * w) ≠ BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), hdst_toNat] at this; omega
      simp only [ht, SymState.toState_getMem, symEmit64.res, memEval, Addr.eval, E.eval,
        hbuf.dst, BitVec.add_zero, if_neg hne]
      rw [hbuf.words w hwlt, word_below_append hwlt]

shrincs_block symEmitVarHi := symRun {} hlp_emit_var_hi 0x1000#64 12
private theorem indepEmitVarHi : allPcIndep hlp_emit_var_hi = true := rfl
private theorem presEmitVarHi : regFilePreserved [.x5, .x16, .x17] symEmitVarHi.res.st.regs = true := rfl

shrincs_block symEmitVarLo := symRun {} hlp_emit_var_lo 0x1000#64 12
private theorem indepEmitVarLo : allPcIndep hlp_emit_var_lo = true := rfl
private theorem presEmitVarLo : regFilePreserved [.x5, .x15, .x16, .x17] symEmitVarLo.res.st.regs = true := rfl

theorem emit_var_body_run {im : Image} {pc : Word}
    (hcHi : CodeAt im pc hlp_emit_var_hi)
    (hcLo : CodeAt im (pc + 20#64) hlp_emit_var_lo)
    (s : MachineState) (hpc : s.pc = pc)
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + W ≤ 22032)
    (v : Word) (hv : v.toNat < 2 ^ W)
    (hx11 : s.getReg .x11 = v) (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, (k = 5 ∨ k = 10) ∧ Steps im s k k t ∧
      t.pc = pc + 40#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + W) (N + v.toNat * 2 ^ P) := by
  have hbc : P % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbc_toNat : (BitVec.ofNat 64 (P % 64)).toNat = P % 64 := bv_ofNat_toNat_of_lt (by omega)
  have hobl1 : symEmitVarHi.res.obligs s := by
    simp [Result.obligs, symEmitVarHi.res, Oblig.all]
  have hst1 := symRun_reloc symEmitVarHi indepEmitVarHi hcHi s hpc hobl1
  set u := symEmitVarHi.res.st.toState s (symEmitVarHi.res.pc.eval s + (pc - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x16, .x17] s u :=
    SymState.regsPreserved presEmitVarHi s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hadd_bc : BitVec.ofNat 64 (P % 64) + BitVec.ofNat 64 W = BitVec.ofNat 64 (P % 64 + W) :=
    bv_ofNat_add _ _
  have hu16 : u.getReg .x16 = BitVec.ofNat 64 (N / 2 ^ (64 * (P / 64))) ||| (v <<< (P % 64)) := by
    simp only [hu, SymState.toState_getReg, symEmitVarHi.res, RegFile.get, E.eval, BinOp.eval,
      hbuf.acc, hbuf.bc, hx11, hbc_toNat, Nat.mod_eq_of_lt hbc]
  have hu17 : u.getReg .x17 = BitVec.ofNat 64 (P % 64 + W) := by
    simp only [hu, SymState.toState_getReg, symEmitVarHi.res, RegFile.get, E.eval, BinOp.eval,
      hbuf.bc, hx12, hadd_bc]
  have hv_ofNat : BitVec.ofNat 64 v.toNat = v := by simp
  have hacc_lt : N / 2 ^ (64 * (P / 64)) < 2 ^ (P % 64) := hbuf.acc_lt
  by_cases hlt64 : P % 64 + W < 64
  ·
    have hult : (BitVec.ofNat 64 (P % 64 + W)).ult 64#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (64#64 : Word).toNat = 64 from rfl,
        decide_eq_true hlt64]
    have hupc : u.pc = pc + 40#64 := by
      simp only [hu, SymState.toState_pc, symEmitVarHi.res, E.eval, BinOp.eval, CmpOp.eval,
        hbuf.bc, hx12, hadd_bc, hult, ↓reduceIte]
      exact bv_reloc_eq pc _ _ rfl
    refine ⟨u, 5, Or.inl rfl,
      Steps.of_eq hst1 (by simp [symEmitVarHi.res]) (by simp [symEmitVarHi.res]),
      hupc, hreg1.mono (by decide), fun a _ => hmem1 a, ?_⟩
    have hqeq : (P + W) / 64 = P / 64 := by omega
    have hmeq : (P + W) % 64 = P % 64 + W := by omega
    refine ⟨append_lt hbuf.lt hv, hPW, ?_, ?_, ?_, ?_⟩
    · rw [hreg1 .x15 (by decide), hbuf.dst, hqeq]
    · rw [hu16, hqeq]
      conv_lhs => rw [← hv_ofNat]
      have hprod : v.toNat * 2 ^ (P % 64) < 2 ^ 64 := by
        have h1 : v.toNat * 2 ^ (P % 64) < 2 ^ W * 2 ^ (P % 64) :=
          Nat.mul_lt_mul_of_pos_right hv (by positivity)
        rw [← pow_add] at h1
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [bv_or_shift_eq_add hacc_lt (by omega) hprod]
      have hpow : 2 ^ P = 2 ^ (P % 64) * 2 ^ (64 * (P / 64)) := by
        rw [← pow_add, show P % 64 + 64 * (P / 64) = P by omega]
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    · rw [hu17, hmeq]
    · intro w hw; rw [hqeq] at hw
      rw [hmem1, hbuf.words w hw, word_below_append hw]
  ·
    have hge64 : 64 ≤ P % 64 + W := by omega
    have hult : (BitVec.ofNat 64 (P % 64 + W)).ult 64#64 = false := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (64#64 : Word).toNat = 64 from rfl,
        decide_eq_false (by omega)]
    have hupc : u.pc = pc + 20#64 := by
      simp only [hu, SymState.toState_pc, symEmitVarHi.res, E.eval, BinOp.eval, CmpOp.eval,
        hbuf.bc, hx12, hadd_bc, hult, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq pc _ _ rfl
    have hu15 : u.getReg .x15 = BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
      rw [hreg1 .x15 (by decide), hbuf.dst]
    have hq_le : P / 64 ≤ 343 := by omega
    have hdst_toNat : (BitVec.ofNat 64 (80 + 8 * (P / 64))).toNat = 80 + 8 * (P / 64) :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl2 : symEmitVarLo.res.obligs u := by
      simp only [Result.obligs, symEmitVarLo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu15, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdst_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hdst_toNat]; omega)
    have hst2 := symRun_reloc symEmitVarLo indepEmitVarLo hcLo u hupc hobl2
    set t := symEmitVarLo.res.st.toState u (symEmitVarLo.res.pc.eval u + ((pc + 20#64) - 0x1000#64)) with ht
    have hreg2 : RegsPreserved [.x5, .x15, .x16, .x17] u t := SymState.regsPreserved presEmitVarLo u _
    have hmem2 : MemEqOutside [(80, 80 + S_BYTES)] u t := by
      apply SymState.memEqOutside u _
      intro kv hkv a ha
      have h0 := ha (80, 80 + S_BYTES) (by simp)
      simp only [symEmitVarLo.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hu15, BitVec.add_zero, hdst_toNat] at this
      unfold S_BYTES at h0; omega
    have hqeq : (P + W) / 64 = P / 64 + 1 := by omega
    have hmeq : (P + W) % 64 = P % 64 + W - 64 := by omega
    have hsub64 : BitVec.ofNat 64 (P % 64 + W) + 0xffffffffffffffc0#64 =
        BitVec.ofNat 64 (P % 64 + W - 64) := by
      rw [show (0xffffffffffffffc0#64 : Word) = -BitVec.ofNat 64 64 from by decide,
        ← BitVec.sub_eq_add_neg, bv_ofNat_sub hge64 (by omega)]
    have hsub_sh : BitVec.ofNat 64 W - BitVec.ofNat 64 (P % 64 + W - 64) =
        BitVec.ofNat 64 (64 - P % 64) := by
      rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    refine ⟨t, 10, Or.inr rfl,
      Steps.of_eq (hst1.trans hst2) (by simp [symEmitVarHi.res, symEmitVarLo.res])
        (by simp [symEmitVarHi.res, symEmitVarLo.res]),
      by simp only [ht, SymState.toState_pc, symEmitVarLo.res, E.eval]
         exact bv_reloc_off pc 20#64 _ _ rfl,
      hreg1.trans hreg2 (by decide) (fun _ h => h),
      fun a ha => (hmem2 a ha).trans (hmem1 a), ?_⟩
    refine ⟨append_lt hbuf.lt hv, hPW, ?_, ?_, ?_, ?_⟩
    · simp only [ht, SymState.toState_getReg, symEmitVarLo.res, RegFile.get, E.eval, BinOp.eval,
        hu15, hqeq]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
    · simp only [ht, SymState.toState_getReg, symEmitVarLo.res, RegFile.get, E.eval, BinOp.eval,
        hreg1 .x11 (by decide), hreg1 .x12 (by decide), hx11, hx12, hu17, hsub64, hsub_sh, hqeq]
      rw [bv_ofNat_toNat_of_lt (by omega : 64 - P % 64 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 64 - P % 64 < 64), acc_next_append hbuf.lt]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]
    · simp only [ht, SymState.toState_getReg, symEmitVarLo.res, RegFile.get, E.eval, BinOp.eval,
        hu17, hsub64, hmeq]
    · intro w hw; rw [hqeq] at hw
      by_cases hweq : w = P / 64
      · subst hweq
        simp only [ht, SymState.toState_getMem, symEmitVarLo.res, memEval, Addr.eval, E.eval,
          hu15, hu16, BitVec.add_zero, ↓reduceIte]
        simpa [hv_ofNat] using word_cur_append hbuf.lt v.isLt
      · have hwlt : w < P / 64 := by omega
        have hne : BitVec.ofNat 64 (80 + 8 * w) ≠ BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), hdst_toNat] at this; omega
        simp only [ht, SymState.toState_getMem, symEmitVarLo.res, memEval, Addr.eval, E.eval,
          hu15, BitVec.add_zero, if_neg hne]
        rw [hmem1, hbuf.words w hwlt, word_below_append hwlt]

theorem emit_var_run {im : Image} {pc : Word}
    (hcHi : CodeAt im pc hlp_emit_var_hi)
    (hcLo : CodeAt im (pc + 20#64) hlp_emit_var_lo)
    (hcRet : CodeAt im (pc + 40#64) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = pc)
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + W ≤ 22032)
    (v : Word) (hv : v.toNat < 2 ^ W)
    (hx11 : s.getReg .x11 = v) (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, k ≤ 11 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + W) (N + v.toNat * 2 ^ P) := by
  obtain ⟨u, k, hk, hst1, hupc, hreg1, hmem1, hbuf1⟩ :=
    emit_var_body_run hcHi hcLo s hpc P N W hbuf hW1 hW63 hPW v hv hx11 hx12
  have hst2 := step_ret_t6 hcRet u hupc
  refine ⟨u.setPC (u.getReg .x31 &&& ~~~1#64), k + 1, by omega, hst1.trans hst2,
    by change u.getReg .x31 &&& ~~~1#64 = _; rw [hreg1 .x31 (by decide)],
    hreg1.trans (setPC_regsPreserved _ u _) (fun _ h => h) (fun _ h => h),
    hmem1.trans (fun _ _ => rfl),
    hbuf1.of_frame (rs := []) rfl rfl rfl (fun _ _ => rfl) (fun _ h => by cases h)⟩

theorem emit_pair_run {im : Image} {base : Word}
    (hc64 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64)
    (hcJump : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) [jumpAt IDX_EMIT_VAR IDX_VARABS])
    (hcHi : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609)) hlp_emit_var_hi)
    (hcLo : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609) + 20#64) hlp_emit_var_lo)
    (hcRet : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609) + 40#64) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR))
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + 64 + W ≤ 22032)
    (v0 v1 : Word) (hv1 : v1.toNat < 2 ^ W)
    (hx10 : s.getReg .x10 = v0) (hx11 : s.getReg .x11 = v1)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, k ≤ 19 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + 64 + W) (N + (v0.toNat + v1.toNat * 2 ^ 64) * 2 ^ P) := by
  obtain ⟨u, hst1, hupc, hreg1, hmem1, hbuf1⟩ :=
    emit64_run hc64 s hpc P N hbuf (by omega) v0 hx10
  have hupc' : u.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR) := by
    rw [hupc, BitVec.add_assoc, bv_ofNat_add]; rfl
  have hstJ0 := step_jumpAt (cur := IDX_EMIT_VAR) (tgt := IDX_VARABS) (by decide) (by decide) hcJump u hupc'
  have hstJ : Steps im u 1 1 (u.setPC (base - BitVec.ofNat 64 (4 * 4611686018427387609))) := by
    rw [BitVec.sub_eq_add_neg,
      show (-(BitVec.ofNat 64 (4 * 4611686018427387609)) : Word) = BitVec.ofNat 64 (4 * IDX_VARABS) from by decide]
    exact hstJ0
  set uj := u.setPC (base - BitVec.ofNat 64 (4 * 4611686018427387609)) with huj
  have hregJ : RegsPreserved [.x5, .x15, .x16, .x17] u uj := setPC_regsPreserved _ u _
  have hmemJ : MemEqOutside [(80, 80 + S_BYTES)] u uj := fun a ha => rfl
  have hbufJ : BitBuf uj (P + 64) (N + v0.toNat * 2 ^ P) :=
    hbuf1.of_frame (rs := []) rfl rfl rfl (fun _ _ => rfl) (fun _ h => by cases h)
  obtain ⟨t, k, hk, hst2, htpc, hreg2, hmem2, hbuf2⟩ :=
    emit_var_run hcHi hcLo hcRet uj rfl (P + 64) (N + v0.toNat * 2 ^ P) W hbufJ
      hW1 hW63 hPW v1 hv1 (by rw [hregJ .x11 (by decide), hreg1 .x11 (by decide), hx11])
      (by rw [hregJ .x12 (by decide), hreg1 .x12 (by decide), hx12])
  have hN : N + v0.toNat * 2 ^ P + v1.toNat * 2 ^ (P + 64) =
      N + (v0.toNat + v1.toNat * 2 ^ 64) * 2 ^ P := by
    rw [pow_add]; ring
  rw [hN] at hbuf2
  refine ⟨t, 7 + (1 + k), by omega, hst1.trans (hstJ.trans hst2),
    by rw [htpc, hregJ .x31 (by decide), hreg1 .x31 (by decide)],
    hreg1.trans (hregJ.trans hreg2 (by decide) (fun _ h => h)) (by decide) (fun _ h => h),
    hmem1.trans (hmemJ.trans hmem2), hbuf2⟩

shrincs_block symPackPath := symRun {} hlp_pack_path 0x1000#64 40
private theorem indepPackPath : allPcIndep hlp_pack_path = true := rfl
private theorem presPackPath :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29]
      symPackPath.res.st.regs = true := rfl

theorem div128_by_u32 {lo hi m : Nat} (hlo : lo < 2 ^ 64) (_hhi : hi < 2 ^ 64)
    (hm0 : 0 < m) (hm32 : m < 2 ^ 32) :
    let q1 := hi / m
    let r1 := hi % m
    let t1 := r1 * 2 ^ 32 + lo / 2 ^ 32
    let qH := t1 / m
    let r2 := t1 % m
    let t2 := r2 * 2 ^ 32 + lo % 2 ^ 32
    let qL := t2 / m
    let q0 := qH * 2 ^ 32 + qL
    t1 < 2 ^ 64 ∧ qH < 2 ^ 32 ∧ t2 < 2 ^ 64 ∧ qL < 2 ^ 32 ∧ q0 < 2 ^ 64 ∧
      (lo + hi * 2 ^ 64) / m = q0 + q1 * 2 ^ 64 := by
  intro q1 r1 t1 qH r2 t2 qL q0
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by norm_num
  have h32pos : (0 : Nat) < 2 ^ 32 := by decide
  have hr1 : r1 < m := Nat.mod_lt hi hm0
  have hloH : lo / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← h64]; exact hlo)
  have hloL : lo % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt lo h32pos
  have ht1_m : t1 < m * 2 ^ 32 := by
    have : (r1 + 1) * 2 ^ 32 ≤ m * 2 ^ 32 := Nat.mul_le_mul_right _ hr1
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have ht1_64 : t1 < 2 ^ 64 := lt_trans ht1_m (by rw [h64]; exact Nat.mul_lt_mul_of_pos_right hm32 h32pos)
  have hqH : qH < 2 ^ 32 := Nat.div_lt_of_lt_mul ht1_m
  have hr2 : r2 < m := Nat.mod_lt t1 hm0
  have ht2_m : t2 < m * 2 ^ 32 := by
    have : (r2 + 1) * 2 ^ 32 ≤ m * 2 ^ 32 := Nat.mul_le_mul_right _ hr2
    rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [t2]; linarith
  have ht2_64 : t2 < 2 ^ 64 := lt_trans ht2_m (by rw [h64]; exact Nat.mul_lt_mul_of_pos_right hm32 h32pos)
  have hqL : qL < 2 ^ 32 := Nat.div_lt_of_lt_mul ht2_m
  have hq0 : q0 < 2 ^ 64 := by
    have : (qH + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hqH
    rw [Nat.add_mul, Nat.one_mul, ← h64] at this; dsimp only [q0]; linarith
  have hdiv_hi : hi = q1 * m + r1 := by
    have := Nat.div_add_mod hi m; rw [Nat.mul_comm] at this; exact this.symm
  have hdiv_t1 : t1 = qH * m + r2 := by
    have := Nat.div_add_mod t1 m; rw [Nat.mul_comm] at this; exact this.symm
  have hdiv_t2 : t2 = qL * m + t2 % m := by
    have := Nat.div_add_mod t2 m; rw [Nat.mul_comm] at this; exact this.symm
  have hlo_eq : lo = lo / 2 ^ 32 * 2 ^ 32 + lo % 2 ^ 32 := by
    have := Nat.div_add_mod lo (2 ^ 32); rw [Nat.mul_comm] at this; exact this.symm
  have htot : lo + hi * 2 ^ 64 = t2 % m + (q0 + q1 * 2 ^ 64) * m := by
    have h1 : t2 % m + qL * m = r2 * 2 ^ 32 + lo % 2 ^ 32 := by rw [Nat.add_comm]; exact hdiv_t2.symm
    have h2 : r2 + qH * m = r1 * 2 ^ 32 + lo / 2 ^ 32 := by rw [Nat.add_comm]; exact hdiv_t1.symm
    calc lo + hi * 2 ^ 64
        = (lo / 2 ^ 32 * 2 ^ 32 + lo % 2 ^ 32) + (q1 * m + r1) * (2 ^ 32 * 2 ^ 32) := by
            rw [← hlo_eq, ← hdiv_hi, h64]
      _ = (r1 * 2 ^ 32 + lo / 2 ^ 32) * 2 ^ 32 + lo % 2 ^ 32 + q1 * 2 ^ 64 * m := by
            rw [h64]; ring
      _ = (r2 + qH * m) * 2 ^ 32 + lo % 2 ^ 32 + q1 * 2 ^ 64 * m := by rw [← h2]
      _ = (r2 * 2 ^ 32 + lo % 2 ^ 32) + qH * 2 ^ 32 * m + q1 * 2 ^ 64 * m := by ring
      _ = (t2 % m + qL * m) + qH * 2 ^ 32 * m + q1 * 2 ^ 64 * m := by rw [← h1]
      _ = t2 % m + (qH * 2 ^ 32 + qL + q1 * 2 ^ 64) * m := by ring
  refine ⟨ht1_64, hqH, ht2_64, hqL, hq0, ?_⟩
  rw [htot, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt (Nat.mod_lt t2 hm0), Nat.zero_add]

theorem inMerkle_parts {nd : Node} (h : InMerkle nd) :
    (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  have hlt128 : nd.toNat < 2 ^ 128 := by
    have : MERKLE_RADIX < 2 ^ 128 := by decide +kernel
    exact lt_trans h this
  unfold nodeLo0 nodeLo1
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
    pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega : nd.toNat < 2 ^ 64 * 2 ^ 64))]
  have := Nat.mod_add_div nd.toNat (2 ^ 64)
  rw [Nat.mul_comm] at this
  exact this

set_option maxRecDepth 20000 in
theorem pack_path_run {im : Image} {base : Word}
    (hcPP : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) hlp_pack_path)
    (hcPPJ : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PPJ)) [jumpAt IDX_PPJ IDX_EMIT_HI])
    (hc64 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64)
    (hcJump : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) [jumpAt IDX_EMIT_VAR IDX_VARABS])
    (hcHi : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609)) hlp_emit_var_hi)
    (hcLo : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609) + 20#64) hlp_emit_var_lo)
    (hcRet : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609) + 40#64) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PATH))
    (P N : Nat) (hbuf : BitBuf s P N)
    (j m wh k : Nat) (hj : j < 36) (hm1 : 1 ≤ m) (hm2 : m < 2048)
    (hwh1 : 1 ≤ wh) (hwh2 : wh ≤ 56) (hk : k < 36) (hPW : P + (64 + wh) ≤ 22032)
    (nd : Node) (hnd : InMerkle nd) (hnode : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 m)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 wh)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (8 * (143 + k)))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64) :
    ∃ t steps cyc, steps ≤ 45 ∧ cyc ≤ 60 ∧ Steps im s steps cyc t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29] s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8)] s t ∧
      BitBuf t (P + (64 + wh)) (N + (nd.toNat / m % 2 ^ (64 + wh)) * 2 ^ P) := by
  have hma_toNat : (BitVec.ofNat 64 (mnodeA j)).toNat = mnodeA j :=
    bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
  have hma8 : BitVec.ofNat 64 (mnodeA j) + 8#64 = BitVec.ofNat 64 (mnodeA j + 8) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have hma8_toNat : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = mnodeA j + 8 := by
    rw [hma8]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
  have hdig_add : 0x1a20#64 + BitVec.ofNat 64 (8 * (143 + k)) =
      BitVec.ofNat 64 (0x1a20 + 8 * (143 + k)) := by
    rw [show (0x1a20#64 : Word) = BitVec.ofNat 64 0x1a20 from rfl, bv_ofNat_add]
  have hdig_toNat : (0x1a20#64 + BitVec.ofNat 64 (8 * (143 + k))).toNat = 0x1a20 + 8 * (143 + k) := by
    rw [hdig_add]; exact bv_ofNat_toNat_of_lt (by omega)
  have hobl : symPackPath.res.obligs s := by
    simp only [Result.obligs, symPackPath.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, hx13, hx14, hx12, BitVec.add_zero, and_true]
    refine ⟨accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hdig_toNat]; omega),
      accessValid_of_nat _ 8 (by rw [hma8_toNat]; unfold mnodeA MEMORY_BYTES; omega)
        (by rw [hma8_toNat]; unfold mnodeA; omega),
      accessValid_of_nat _ 8 (by rw [hma_toNat]; unfold mnodeA MEMORY_BYTES; omega)
        (by rw [hma_toNat]; unfold mnodeA; omega)⟩
  have hst1 := symRun_reloc symPackPath indepPackPath hcPP s hpc hobl
  set u := symPackPath.res.st.toState s
    (symPackPath.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] s u :=
    SymState.regsPreserved presPackPath s _
  have hmem1 : MemEqOutside [(0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8)] s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8) (by simp)
    simp only [symPackPath.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, BinOp.eval, hx14, hx12, BitVec.add_zero, hdig_toNat] at this
    omega
  set lo := (nodeLo0 nd).toNat
  set hi := (nodeLo1 nd).toNat
  have hlo_lt : lo < 2 ^ 64 := (nodeLo0 nd).isLt
  have hhi_lt : hi < 2 ^ 64 := (nodeLo1 nd).isLt
  have hm_toNat : (BitVec.ofNat 64 m).toNat = m := bv_ofNat_toNat_of_lt (by omega)
  have hm_ne : BitVec.ofNat 64 m ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0; rw [hm_toNat] at this; simp at this; omega
  obtain ⟨ht1_64, hqH_lt, ht2_64, hqL_lt, hq0_lt, hdiv_eq⟩ :=
    div128_by_u32 hlo_lt hhi_lt (by omega) (by omega : m < 2 ^ 32)
  rw [inMerkle_parts hnd] at hdiv_eq
  set q1 := hi / m
  set r1 := hi % m
  set t1 := r1 * 2 ^ 32 + lo / 2 ^ 32
  set qH := t1 / m
  set r2 := t1 % m
  set t2 := r2 * 2 ^ 32 + lo % 2 ^ 32
  set qL := t2 / m
  set q0 := qH * 2 ^ 32 + qL
  have h64_32 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by norm_num
  have h32pos : (0 : Nat) < 2 ^ 32 := by decide
  have hq1_lt : q1 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt
  have hr1_lt : r1 < 2 ^ 32 := lt_trans (Nat.mod_lt hi (by omega)) (by omega)
  have hr2_lt : r2 < 2 ^ 32 := lt_trans (Nat.mod_lt t1 (by omega)) (by omega)
  have hrv_div1 : rv64_divu (nodeLo1 nd) (BitVec.ofNat 64 m) = BitVec.ofNat 64 q1 := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hm_ne, hm_toNat, bv_ofNat_toNat_of_lt hq1_lt]
  have hrv_rem1 : rv64_remu (nodeLo1 nd) (BitVec.ofNat 64 m) = BitVec.ofNat 64 r1 := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hm_ne, hm_toNat, bv_ofNat_toNat_of_lt (by omega : r1 < 2 ^ 64)]
  have ht1_bv : (BitVec.ofNat 64 r1 <<< 32) ||| (nodeLo0 nd >>> 32) = BitVec.ofNat 64 t1 := by
    have hloH_bv : nodeLo0 nd >>> 32 = BitVec.ofNat 64 (lo / 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hlo_lt)]
    rw [hloH_bv, BitVec.or_comm]
    have hloH_lt : lo / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← h64_32]; exact hlo_lt)
    have hr1_mul : r1 * 2 ^ 32 < 2 ^ 64 := by rw [h64_32]; exact Nat.mul_lt_mul_of_pos_right hr1_lt h32pos
    rw [bv_or_shift_eq_add hloH_lt (by decide) hr1_mul]
    congr 1; omega
  have hrv_div2 : rv64_divu (BitVec.ofNat 64 t1) (BitVec.ofNat 64 m) = BitVec.ofNat 64 qH := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hm_ne, bv_ofNat_toNat_of_lt ht1_64, hm_toNat,
      bv_ofNat_toNat_of_lt (lt_trans hqH_lt (by norm_num))]
  have hrv_rem2 : rv64_remu (BitVec.ofNat 64 t1) (BitVec.ofNat 64 m) = BitVec.ofNat 64 r2 := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hm_ne, bv_ofNat_toNat_of_lt ht1_64, hm_toNat,
      bv_ofNat_toNat_of_lt (lt_trans hr2_lt (by norm_num))]
  have ht2_bv : (BitVec.ofNat 64 r2 <<< 32) ||| ((nodeLo0 nd <<< 32) >>> 32) = BitVec.ofNat 64 t2 := by
    have hloL_bv : (nodeLo0 nd <<< 32) >>> 32 = BitVec.ofNat 64 (lo % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_shl_shr_toNat _ 32 (by decide), show (64 - 32 : Nat) = 32 from rfl,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ h32pos) (by norm_num))]
    rw [hloL_bv, BitVec.or_comm]
    have hr2_mul : r2 * 2 ^ 32 < 2 ^ 64 := by rw [h64_32]; exact Nat.mul_lt_mul_of_pos_right hr2_lt h32pos
    rw [bv_or_shift_eq_add (Nat.mod_lt _ h32pos) (by decide) hr2_mul]
    congr 1; omega
  have hrv_div3 : rv64_divu (BitVec.ofNat 64 t2) (BitVec.ofNat 64 m) = BitVec.ofNat 64 qL := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ hm_ne, bv_ofNat_toNat_of_lt ht2_64, hm_toNat,
      bv_ofNat_toNat_of_lt (lt_trans hqL_lt (by norm_num))]
  have hq0_bv : (BitVec.ofNat 64 qH <<< 32) ||| BitVec.ofNat 64 qL = BitVec.ofNat 64 q0 := by
    have hqH_mul : qH * 2 ^ 32 < 2 ^ 64 := by rw [h64_32]; exact Nat.mul_lt_mul_of_pos_right hqH_lt h32pos
    rw [BitVec.or_comm, bv_or_shift_eq_add hqL_lt (by decide) hqH_mul]
    congr 1; omega
  have hwh_toNat : (BitVec.ofNat 64 wh).toNat = wh := bv_ofNat_toNat_of_lt (by omega)
  have hsh_sub : (64#64 : Word) - BitVec.ofNat 64 wh = BitVec.ofNat 64 (64 - wh) :=
    bv_ofNat_sub (by omega) (by decide)
  have hsh_toNat : (BitVec.ofNat 64 (64 - wh)).toNat = 64 - wh := bv_ofNat_toNat_of_lt (by omega)
  have hq1_hi : BitVec.ofNat 64 q1 >>> wh = BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hq1_lt, Nat.shiftRight_eq_div_pow,
      hdiv_eq, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hq0_lt, Nat.zero_add,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hq1_lt)]
  have hq1_lo : (BitVec.ofNat 64 q1 <<< (64 - wh)) >>> (64 - wh) = BitVec.ofNat 64 (q1 % 2 ^ wh) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ (64 - wh) (by omega), bv_ofNat_toNat_of_lt hq1_lt,
      show 64 - (64 - wh) = wh by omega,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity))
        (Nat.pow_lt_pow_right (by decide) (by omega : wh < 64)))]
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 q0 := by
    simp only [hu, SymState.toState_getReg, symPackPath.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hx10, hx13, BitVec.add_zero, hnode.1, hnode.2.1,
      hrv_rem1, show (32#64 : Word).toNat % 64 = 32 from rfl, ht1_bv, hrv_div2, hrv_rem2,
      ht2_bv, hrv_div3, hq0_bv]
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 (q1 % 2 ^ wh) := by
    simp only [hu, SymState.toState_getReg, symPackPath.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hx10, hx11, hx13, BitVec.add_zero, hnode.2.1,
      hrv_div1, hsh_sub, hsh_toNat, Nat.mod_eq_of_lt (by omega : 64 - wh < 64), hq1_lo]
  have hu12 : u.getReg .x12 = BitVec.ofNat 64 wh := by
    simp only [hu, SymState.toState_getReg, symPackPath.res, RegFile.get, E.eval, BinOp.eval,
      hx11, BitVec.add_zero]
  have hu13 : u.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) := by
    simp only [hu, SymState.toState_getReg, symPackPath.res, RegFile.get, E.eval, BinOp.eval, hx13]
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    congr 1
  have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
      BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) := by
    simp only [hu, SymState.toState_getMem, symPackPath.res, memEval, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hx10, hx11, hx12, hx13, hx14,
      BitVec.add_zero, hdig_add, ↓reduceIte, hnode.2.1, hrv_div1, hwh_toNat,
      Nat.mod_eq_of_lt (by omega : wh < 64), hq1_hi]
  have hupc0 : u.pc = base + BitVec.ofNat 64 (4 * IDX_PPJ) := by
    simp only [hu, SymState.toState_pc, symPackPath.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_PACK_PATH)) _ _ (by decide)
  -- Yukon X3: jump to the moved `emit_pair`
  have hstJ := step_jumpAt (cur := IDX_PPJ) (tgt := IDX_EMIT_HI) (by decide) (.inr ⟨by decide, by decide⟩)
    hcPPJ u hupc0
  rw [show BitVec.ofNat 64 (4 * IDX_EMIT_HI) = BitVec.ofNat 64 (4 * IDX_EMIT_PAIR) from by decide] at hstJ
  have hbuf1 : BitBuf u P N :=
    hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide))
      hmem1 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)
  have hq1_mod_lt : (BitVec.ofNat 64 (q1 % 2 ^ wh)).toNat < 2 ^ wh := by
    rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity))
      (Nat.pow_lt_pow_right (by decide) (by omega : wh < 64)))]
    exact Nat.mod_lt _ (by positivity)
  set X : Word := base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR) with hX
  obtain ⟨t, k2, hk2, hst2, htpc, hreg2, hmem2, hbuf2⟩ :=
    emit_pair_run hc64 hcJump hcHi hcLo hcRet (u.setPC X) rfl P N wh
      (hbuf1.of_frame (rs := []) MachineState.getReg_setPC MachineState.getReg_setPC MachineState.getReg_setPC
        (fun _ _ => MachineState.getMem_setPC) (fun _ h => by cases h)) hwh1 (by omega)
      (by omega) (BitVec.ofNat 64 q0) (BitVec.ofNat 64 (q1 % 2 ^ wh)) hq1_mod_lt
      (MachineState.getReg_setPC.trans hu10) (MachineState.getReg_setPC.trans hu11)
      (MachineState.getReg_setPC.trans hu12)
  have hmod_eq : (BitVec.ofNat 64 q0).toNat + (BitVec.ofNat 64 (q1 % 2 ^ wh)).toNat * 2 ^ 64 =
      nd.toNat / m % 2 ^ (64 + wh) := by
    rw [bv_ofNat_toNat_of_lt hq0_lt,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity))
        (Nat.pow_lt_pow_right (by decide) (by omega : wh < 64))),
      hdiv_eq, pow_add, Nat.mod_mul,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq0_lt,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hq0_lt, Nat.zero_add,
      Nat.mul_comm (2 ^ 64)]
  rw [hmod_eq, Nat.add_assoc] at hbuf2
  have hreg2' : RegsPreserved [.x5, .x15, .x16, .x17] u t := fun r hr =>
    (hreg2 r hr).trans MachineState.getReg_setPC
  have hmem2' : MemEqOutside [(80, 80 + S_BYTES)] u t := fun a ha =>
    (hmem2 a ha).trans MachineState.getMem_setPC
  refine ⟨t, 25 + 1 + k2, 40 + 1 + k2, by omega, by omega,
    ((Steps.of_eq hst1 (by simp [symPackPath.res]) (by simp [symPackPath.res])).trans hstJ).trans hst2,
    by rw [htpc, MachineState.getReg_setPC, hreg1 .x31 (by decide)],
    hreg1.trans hreg2' (by decide) (by decide),
    by rw [hreg2' .x13 (by decide), hu13],
    ?_, ?_, hbuf2⟩
  · rw [hmem2' _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold S_BYTES; omega)]
    exact hudig
  · refine (hmem1.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ha _ (by simp))).trans (hmem2'.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ha _ (by simp)))

def Limbs38At (s : MachineState) (ls : List Nat) : Prop :=
  ls.length = 38 ∧ FracCodec.LimbsOK ls ∧
  ∀ i < 38, s.getMem (BitVec.ofNat 64 (0x1800 + 8 * i)) = BitVec.ofNat 64 (ls.getD i 0)

shrincs_block symMulAddPre := symRun {} hlp_muladd_pre 0x1000#64 12
private theorem indepMulAddPre : allPcIndep hlp_muladd_pre = true := rfl
private theorem presMulAddPre : regFilePreserved [.x5, .x6, .x7] symMulAddPre.res.st.regs = true := rfl

shrincs_block symMulAddLoop := symRun {} hlp_muladd_loop 0x1000#64 16
private theorem indepMulAddLoop : allPcIndep hlp_muladd_loop = true := rfl
private theorem presMulAddLoop : regFilePreserved [.x5, .x7, .x28, .x29] symMulAddLoop.res.st.regs = true := rfl

theorem muladd_loop_run {im : Image} {pc : Word} (hc : CodeAt im pc hlp_muladd_loop)
    (D : Nat) (hD : D ≤ 2 ^ 32) :
    ∀ (rem : Nat) (idx : Nat) (_hsum : idx + (rem + 1) = 38)
      (ls : List Nat) (_hlen : ls.length = rem + 1) (_hok : FracCodec.LimbsOK ls)
      (c : Nat) (_hc : c < 2 ^ 32) (s : MachineState),
      s.pc = pc →
      s.getReg .x5 = BitVec.ofNat 64 (0x1800 + 8 * idx) →
      s.getReg .x6 = 0x1930#64 →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 D →
      (∀ i < rem + 1, s.getMem (BitVec.ofNat 64 (0x1800 + 8 * (idx + i))) = BitVec.ofNat 64 (ls.getD i 0)) →
      ∃ t, Steps im s (9 * (rem + 1)) (12 * (rem + 1)) t ∧
        t.pc = pc + 36#64 ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(0x1800 + 8 * idx, 0x1930)] s t ∧
        (∀ i < rem + 1, t.getMem (BitVec.ofNat 64 (0x1800 + 8 * (idx + i))) =
          BitVec.ofNat 64 ((FracCodec.mulAddLimbs32 D ls c).1.getD i 0)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum ls hlen hok c hc_lt s hpc hx5 hx6 hx7 hx10 hmem_in
    rcases ls with _ | ⟨l, ls'⟩
    · simp at hlen
    have hnil : ls' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    have hl : l < 2 ^ 32 := hok l (by simp)
    have hno := FracCodec.mulAddStep_noOverflow hD hl hc_lt
    have hcur_toNat : (BitVec.ofNat 64 (0x1800 + 8 * idx)).toNat = 0x1800 + 8 * idx :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl : symMulAddLoop.res.obligs s := by
      simp only [Result.obligs, symMulAddLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx5, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hcur_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hcur_toNat]; omega)
    have hst := symRun_reloc symMulAddLoop indepMulAddLoop hc s hpc hobl
    set t := symMulAddLoop.res.st.toState s (symMulAddLoop.res.pc.eval s + (pc - 0x1000#64)) with ht
    have hadd8 : BitVec.ofNat 64 (0x1800 + 8 * idx) + 8#64 = 0x1930#64 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hultF : (0x1930#64 : Word).ult 0x1930#64 = false := by decide
    have hs0 : s.getMem (BitVec.ofNat 64 (0x1800 + 8 * idx)) = BitVec.ofNat 64 l := by
      simpa using hmem_in 0 (by omega)
    have hprod : BitVec.ofNat 64 l * BitVec.ofNat 64 D + BitVec.ofNat 64 c =
        BitVec.ofNat 64 (l * D + c) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul,
        bv_ofNat_toNat_of_lt (by omega : l < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : D < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        bv_ofNat_toNat_of_lt hno.1]
      rw [Nat.mod_eq_of_lt (by omega : l * D < 2 ^ 64), Nat.mod_eq_of_lt hno.1]
    refine ⟨t, Steps.of_eq hst (by simp [symMulAddLoop.res]) (by simp [symMulAddLoop.res]),
      by simp only [ht, SymState.toState_pc, symMulAddLoop.res, E.eval, BinOp.eval, CmpOp.eval,
           hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_eq pc _ _ rfl,
      SymState.regsPreserved presMulAddLoop s _, ?_, ?_⟩
    · apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1800 + 8 * idx, 0x1930) (by simp)
      simp only [symMulAddLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, hcur_toNat] at this; omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [ht, SymState.toState_getMem, symMulAddLoop.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx5, hx7, hx10, BitVec.add_zero, Nat.add_zero,
        ↓reduceIte, hs0, hprod, FracCodec.mulAddLimbs32, List.getD_cons_zero]
      apply BitVec.eq_of_toNat_eq
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl, bv_shl_shr_toNat _ 32 (by decide),
        show (64 - 32 : Nat) = 32 from rfl, bv_ofNat_toNat_of_lt hno.1,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  | succ k ih =>
    intro idx hsum ls hlen hok c hc_lt s hpc hx5 hx6 hx7 hx10 hmem_in
    rcases ls with _ | ⟨l, ls'⟩
    · simp at hlen
    have hl : l < 2 ^ 32 := hok l (by simp)
    have hok' : FracCodec.LimbsOK ls' := fun x hx => hok x (by simp [hx])
    have hno := FracCodec.mulAddStep_noOverflow hD hl hc_lt
    have hcur_toNat : (BitVec.ofNat 64 (0x1800 + 8 * idx)).toNat = 0x1800 + 8 * idx :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl : symMulAddLoop.res.obligs s := by
      simp only [Result.obligs, symMulAddLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx5, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hcur_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hcur_toNat]; omega)
    have hst1 := symRun_reloc symMulAddLoop indepMulAddLoop hc s hpc hobl
    set u := symMulAddLoop.res.st.toState s (symMulAddLoop.res.pc.eval s + (pc - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 (0x1800 + 8 * idx) + 8#64 =
        BitVec.ofNat 64 (0x1800 + 8 * (idx + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hultT : (BitVec.ofNat 64 (0x1800 + 8 * (idx + 1))).ult 0x1930#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (0x1930#64 : Word).toNat = 0x1930 from rfl,
        decide_eq_true (by omega)]
    have hupc : u.pc = pc := by
      simp only [hu, SymState.toState_pc, symMulAddLoop.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx6, hadd8, hultT, ↓reduceIte]
      have h := bv_reloc_eq pc 0x1000#64 0#64 rfl
      simp only [BitVec.add_zero] at h
      exact h
    have hreg1 : RegsPreserved [.x5, .x7, .x28, .x29] s u := SymState.regsPreserved presMulAddLoop s _
    have hmem1 : MemEqOutside [(0x1800 + 8 * idx, 0x1800 + 8 * (idx + 1))] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1800 + 8 * idx, 0x1800 + 8 * (idx + 1)) (by simp)
      simp only [symMulAddLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, hcur_toNat] at this; omega
    have hs0 : s.getMem (BitVec.ofNat 64 (0x1800 + 8 * idx)) = BitVec.ofNat 64 l := by
      simpa using hmem_in 0 (by omega)
    have hprod : BitVec.ofNat 64 l * BitVec.ofNat 64 D + BitVec.ofNat 64 c =
        BitVec.ofNat 64 (l * D + c) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul,
        bv_ofNat_toNat_of_lt (by omega : l < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : D < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        bv_ofNat_toNat_of_lt hno.1]
      rw [Nat.mod_eq_of_lt (by omega : l * D < 2 ^ 64), Nat.mod_eq_of_lt hno.1]
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 ((l * D + c) / 2 ^ 32) := by
      simp only [hu, SymState.toState_getReg, symMulAddLoop.res, RegFile.get, E.eval, BinOp.eval,
        UnOp.eval, LoadKind.fromWord, hx5, hx7, hx10, BitVec.add_zero, hs0, hprod]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, show (32#64 : Word).toNat % 64 = 32 from rfl,
        Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hno.1,
        bv_ofNat_toNat_of_lt (by omega : (l * D + c) / 2 ^ 32 < 2 ^ 64)]
    have hu0 : u.getMem (BitVec.ofNat 64 (0x1800 + 8 * idx)) = BitVec.ofNat 64 ((l * D + c) % 2 ^ 32) := by
      simp only [hu, SymState.toState_getMem, symMulAddLoop.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx5, hx7, hx10, BitVec.add_zero,
        ↓reduceIte, hs0, hprod]
      apply BitVec.eq_of_toNat_eq
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl, bv_shl_shr_toNat _ 32 (by decide),
        show (64 - 32 : Nat) = 32 from rfl, bv_ofNat_toNat_of_lt hno.1,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    obtain ⟨t, hst2, htpc, hreg2, hmem2, hlimbs2⟩ :=
      ih (idx + 1) (by omega) ls' (by simpa using hlen) hok' ((l * D + c) / 2 ^ 32) hno.2 u hupc
        (by simp [hu, symMulAddLoop.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8])
        (by rw [hreg1 .x6 (by decide), hx6]) hu7
        (by rw [hreg1 .x10 (by decide), hx10])
        (fun i hi => by
          rw [hmem1 _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have h := hmem_in (i + 1) (by omega)
          simpa [show idx + (i + 1) = idx + 1 + i by omega] using h)
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [symMulAddLoop.res]; omega)
        (by simp [symMulAddLoop.res]; omega),
      htpc, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · refine (hmem1.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        have h0 := ha (0x1800 + 8 * idx, 0x1930) (by simp); omega)).trans
        (hmem2.mono (fun a ha r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          have h0 := ha (0x1800 + 8 * idx, 0x1930) (by simp); omega))
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, hmem2 _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          left; rw [hcur_toNat]; omega), hu0]
        rfl
      | succ i' =>
        have h := hlimbs2 i' (by omega)
        simpa [FracCodec.mulAddLimbs32, show idx + (i' + 1) = idx + 1 + i' by omega] using h

theorem muladd_run {im : Image} {base : Word}
    (hcPre : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427386630)) hlp_muladd_pre)
    (hcLoop : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427386630) + BitVec.ofNat 64 20) hlp_muladd_loop)
    (hcRet : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427386630) + BitVec.ofNat 64 56) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base - BitVec.ofNat 64 (4 * 4611686018427386630))
    (ls : List Nat) (hls : Limbs38At s ls)
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc_lt : c < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + c < 2 ^ 1216)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D) (hx11 : s.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ t ls', Steps im s 348 462 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + c := by
  have hobl1 : symMulAddPre.res.obligs s := by
    simp [Result.obligs, symMulAddPre.res, Oblig.all]
  have hst1 := symRun_reloc symMulAddPre indepMulAddPre hcPre s hpc hobl1
  set u := symMulAddPre.res.st.toState s
    (symMulAddPre.res.pc.eval s + ((base - BitVec.ofNat 64 (4 * 4611686018427386630)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved presMulAddPre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base - BitVec.ofNat 64 (4 * 4611686018427386630) + BitVec.ofNat 64 20 := by
    simp only [hu, SymState.toState_pc, symMulAddPre.res, E.eval]
    bv_omega
  obtain ⟨v, hst2, hvpc, hreg2, hmem2, hlimbs2⟩ :=
    muladd_loop_run hcLoop D hD 37 0 (by decide) ls hls.1 hls.2.1 c hc_lt u hupc
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval, hx11])
      (by rw [hreg1 .x10 (by decide), hx10])
      (fun i hi => by rw [hmem1]; simpa using hls.2.2 i hi)
  have hvpc' : v.pc = base - BitVec.ofNat 64 (4 * 4611686018427386630) + BitVec.ofNat 64 56 := by
    rw [hvpc]; bv_omega
  have hst3 := step_ret_t6 hcRet v hvpc'
  set ls' := (FracCodec.mulAddLimbs32 D ls c).1
  have hspec := FracCodec.mulAddLimbs32_spec D ls c
  rw [hls.1] at hspec
  have hcarry0 : (FracCodec.mulAddLimbs32 D ls c).2 = 0 := by
    have : 2 ^ (32 * 38) * (FracCodec.mulAddLimbs32 D ls c).2 < 2 ^ (32 * 38) := by
      have h1216 : (32 * 38 : Nat) = 1216 := rfl
      omega
    rcases Nat.eq_zero_or_pos (FracCodec.mulAddLimbs32 D ls c).2 with h0 | hpos
    · exact h0
    · exfalso
      have := Nat.le_mul_of_pos_right (2 ^ (32 * 38)) hpos
      omega
  have hval : FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + c := by
    rw [hcarry0, Nat.mul_zero, Nat.add_zero] at hspec; exact hspec
  refine ⟨v.setPC (v.getReg .x31 &&& ~~~1#64), ls',
    Steps.of_eq ((hst1.trans hst2).trans hst3) (by simp [symMulAddPre.res]) (by simp [symMulAddPre.res]),
    by change v.getReg .x31 &&& ~~~1#64 = _; rw [hreg2 .x31 (by decide), hreg1 .x31 (by decide)],
    (hreg1.trans hreg2 (by decide) (by decide)).trans (setPC_regsPreserved _ v _) (fun _ h => h) (fun _ h => h),
    fun a ha => (hmem2 a ha).trans (hmem1 a),
    ⟨by simp [ls', hls.1], (FracCodec.mulAddLimbs32_ok hD hls.2.1 hc_lt).1,
     fun i hi => by simpa using hlimbs2 i hi⟩, hval⟩

private theorem wire_consts :
    S_BYTES = 2754 ∧ OFF_CHAIN = 91 ∧ OFF_TOP = 16184 ∧ OFF_CARRY = 16264 ∧
    OFF_STREAM = 16684 ∧ OFF_SMALL = 20829 ∧ AUTH0_LO = 105 ∧ N_MERKLE = 36 ∧
    STREAM_BITS = 4145 := by decide

theorem ofBits_getLsbD (n : Nat) (f : Nat → Bool) (k : Nat) (hk : k < n) :
    (ofBits n f).getLsbD k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ofBits, BitVec.getLsbD_cons]
    by_cases heq : k = n
    · subst heq; simp
    · simp [heq, ih (by omega)]

structure HelpersAt (im : Image) (base : Word) : Prop where
  unpack     : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_UNPACK)) unpackCode
  packPath   : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) hlp_pack_path
  ppJump     : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PPJ)) [jumpAt IDX_PPJ IDX_EMIT_HI]
  emit64     : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64
  emitJump   : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) [jumpAt IDX_EMIT_VAR IDX_VARABS]
  emitVarHi  : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609)) hlp_emit_var_hi
  emitVarLo  : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609) + 20#64) hlp_emit_var_lo
  emitRet    : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609) + 40#64) [W_RET_T6]
  mulAddPre  : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427386630)) hlp_muladd_pre
  mulAddLoop : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427386630) + BitVec.ofNat 64 20) hlp_muladd_loop
  mulAddRet  : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427386630) + BitVec.ofNat 64 56) [W_RET_T6]
  quad       : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_QUAD)) quadCode

theorem CodeAt.split {im : Image} {base : Word} {off len : Nat} {a b : List (BitVec 32)}
    (h : CodeAt im (base + BitVec.ofNat 64 (4 * off)) (a ++ b)) (hlen : a.length = len) :
    CodeAt im (base + BitVec.ofNat 64 (4 * off)) a ∧
    CodeAt im (base + BitVec.ofNat 64 (4 * (off + len))) b :=
  ⟨CodeAt.append_left h, CodeAt.of_eq_pc (CodeAt.append_right h) (by rw [hlen]; exact pc_add_off base off len)⟩

theorem CodeAt.splitAt {im : Image} {pc : Word} {a b : List (BitVec 32)} {len : Nat}
    (h : CodeAt im pc (a ++ b)) (hlen : a.length = len) :
    CodeAt im pc a ∧ CodeAt im (pc + BitVec.ofNat 64 (4 * len)) b :=
  ⟨CodeAt.append_left h, by rw [← hlen]; exact CodeAt.append_right h⟩

theorem bv_ret_base_align {im : Image} {base : Word} {off : Nat} {c : List (BitVec 32)}
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * off)) c) (hoff : 4 * off < 2 ^ 64)
    (k : Nat) (hk : 4 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  have hba : base.toNat % 4 = 0 := by
    have h := hc.2.1
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hoff] at h
    have h1 : (base.toNat + 4 * off) % 2 ^ 64 % 4 = (base.toNat + 4 * off) % 4 :=
      Nat.mod_mod_of_dvd _ (by decide)
    omega
  apply bv_and_not_one_of_even
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hk]
  have h1 : (base.toNat + 4 * k) % 2 ^ 64 % 2 = (base.toNat + 4 * k) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  omega

theorem helpersAt_of_seg6 {im : Image} {base : Word}
    (h : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_UNPACK)) seg6)
    (htail : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) packTail)
    (hmul : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427386630)) hlpMuladd)
    (hvar : CodeAt im (base - BitVec.ofNat 64 (4 * 4611686018427387609)) hlpEmitVar) : HelpersAt im base := by
  obtain ⟨dec, h⟩ := CodeAt.split (a := unpackCode) (b := oldHelpers) h (len := 8) rfl
  change CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) oldHelpers at h
  unfold oldHelpers at h
  obtain ⟨h1, hPJ⟩ := CodeAt.split h (len := 25) rfl
  have hPJ' : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PPJ)) [jumpAt IDX_PPJ IDX_EMIT_HI] := hPJ
  unfold packTail at htail
  obtain ⟨p2, hQ⟩ := CodeAt.split htail (len := 8) rfl
  have hQ' : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_QUAD)) quadCode := hQ
  obtain ⟨h2, hJ⟩ := CodeAt.split p2 (len := 7) rfl
  have hJ' : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) [jumpAt IDX_EMIT_VAR IDX_VARABS] := hJ
  unfold hlpMuladd at hmul
  obtain ⟨q1, h8⟩ := CodeAt.splitAt hmul (len := 14) (by decide)
  obtain ⟨h6, h7⟩ := CodeAt.splitAt q1 (len := 5) (by decide)
  unfold hlpEmitVar at hvar
  obtain ⟨v1, hRet⟩ := CodeAt.splitAt hvar (len := 10) (by decide)
  obtain ⟨h3, h4⟩ := CodeAt.splitAt v1 (len := 5) (by decide)
  exact ⟨dec, h1, hPJ', h2, hJ', h3, h4, hRet, h6, h7, h8, hQ'⟩

shrincs_block symSeg0Pre := symRun {} seg0_pre 0x1000#64 16
private theorem indepSeg0Pre : allPcIndep seg0_pre = true := rfl
private theorem presSeg0Pre :
    regFilePreserved [.x5, .x10, .x11, .x12, .x14, .x15, .x16, .x17]
      symSeg0Pre.res.st.regs = true := rfl

theorem salt_parts (r : MRVal) :
    (r.extractLsb' 0 64).toNat + ((r.extractLsb' 64 SALT_HI).setWidth 64).toNat * 2 ^ 64 = r.toNat ∧
    ((r.extractLsb' 64 SALT_HI).setWidth 64).toNat < 2 ^ 27 := by
  have hsh : SALT_HI = 27 := rfl
  have hrlt : r.toNat < 2 ^ 91 := r.isLt
  have hhi_lt : (r.extractLsb' 64 SALT_HI).toNat < 2 ^ 27 := by
    rw [hsh]; exact (r.extractLsb' 64 27).isLt
  have hsw : ((r.extractLsb' 64 SALT_HI).setWidth 64).toNat = (r.extractLsb' 64 SALT_HI).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans hhi_lt (by decide))]
  refine ⟨?_, by rw [hsw]; exact hhi_lt⟩
  rw [hsw, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow, hsh,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      have : (2 : Nat) ^ 64 * 2 ^ 27 = 2 ^ 91 := by rw [← pow_add]
      linarith))]
  have := Nat.mod_add_div r.toNat (2 ^ 64)
  rw [Nat.mul_comm] at this; exact this

theorem stage0_run {im : Image} {base : Word}
    (hc0 : CodeAt im base seg0) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base) (p : ParsedSig) (nds : List Node)
    (hpm : PackMem s p nds) :
    ∃ t k, k ≤ 29 ∧ Steps im s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG1) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t OFF_CHAIN p.r.toNat := by
  have hcPre : CodeAt im base seg0_pre := CodeAt.append_left hc0
  have hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 9)) [callAt 9 IDX_EMIT_PAIR] :=
    CodeAt.append_right hc0
  have hobl : symSeg0Pre.res.obligs s := by
    simp [Result.obligs, symSeg0Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst1 := symRun_reloc symSeg0Pre indepSeg0Pre hcPre s hpc hobl
  set u := symSeg0Pre.res.st.toState s (symSeg0Pre.res.pc.eval s + (base - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x10, .x11, .x12, .x14, .x15, .x16, .x17] s u :=
    SymState.regsPreserved presSeg0Pre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [hu, SymState.toState_pc, symSeg0Pre.res, E.eval]
    exact bv_reloc_eq base _ _ (by decide)
  have hst2 := step_callAt (cur := 9) (tgt := IDX_EMIT_PAIR) (by decide) (.inr ⟨by decide, by decide⟩) hcCall u hupc
  set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 10))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
  have hbuf0 : BitBuf v 0 0 := by
    refine ⟨by decide, by decide, ?_, ?_, ?_, fun w hw => by omega⟩
    · rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
    · rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
    · rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
  have hsp := salt_parts p.r
  have hv10 : v.getReg .x10 = p.r.extractLsb' 0 64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [hu, SymState.toState_getReg, symSeg0Pre.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord]
    exact hpm.r0
  have hv11 : v.getReg .x11 = (p.r.extractLsb' 64 SALT_HI).setWidth 64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [hu, SymState.toState_getReg, symSeg0Pre.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord]
    exact hpm.r1
  have hv12 : v.getReg .x12 = BitVec.ofNat 64 27 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [hu, symSeg0Pre.res, RegFile.get, E.eval]
  have hv14 : v.getReg .x14 = 0x1a20#64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
  have hv31 : v.getReg .x31 = base + BitVec.ofNat 64 (4 * 10) := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  obtain ⟨t, k3, hk3, hst3, htpc, hreg3, hmem3, hbuf3⟩ :=
    emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl 0 0 27 hbuf0
      (by decide) (by decide) (by decide) _ _ hsp.2 hv10 hv11 hv12
  have hN : 0 + ((p.r.extractLsb' 0 64).toNat + ((p.r.extractLsb' 64 SALT_HI).setWidth 64).toNat * 2 ^ 64) * 2 ^ 0 =
      p.r.toNat := by rw [Nat.zero_add, pow_zero, Nat.mul_one]; exact hsp.1
  rw [hN] at hbuf3
  have hreg2 : RegsPreserved [.x31] u v :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  refine ⟨t, 9 + 1 + k3, by omega,
    ((Steps.of_eq hst1 (by simp [symSeg0Pre.res]) (by simp [symSeg0Pre.res])).trans hst2).trans hst3,
    by rw [htpc, hv31]; exact bv_ret_align hc0 10,
    (hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide),
    by rw [hreg3 .x14 (by decide), hv14],
    fun a ha => (hmem3 a ha).trans (hmem1 a),
    hbuf3⟩

shrincs_block symSeg1Init := symRun {} seg1_init 0x1000#64 8
private theorem indepSeg1Init : allPcIndep seg1_init = true := rfl
private theorem presSeg1Init : regFilePreserved [.x13, .x28, .x29] symSeg1Init.res.st.regs = true := rfl

shrincs_block symSeg1Body := symRun {} seg1_body 0x1000#64 16
private theorem indepSeg1Body : allPcIndep seg1_body = true := rfl
private theorem presSeg1Body :
    regFilePreserved [.x6, .x7, .x10, .x11, .x12] symSeg1Body.res.st.regs = true := rfl

shrincs_block symSeg1Tail := symRun {} seg1_tail 0x1000#64 8
private theorem indepSeg1Tail : allPcIndep seg1_tail = true := rfl
private theorem presSeg1Tail : regFilePreserved [.x13, .x29] symSeg1Tail.res.st.regs = true := rfl

theorem node_split121 (nd : Node) :
    (nodeLo1 nd >>> 57 ||| BitVec.ofNat 64 (nodeHiBit nd) <<< 7) = BitVec.ofNat 64 (nd.toNat / 2 ^ 121) ∧
    (nodeLo0 nd).toNat + (((nodeLo1 nd <<< 7) >>> 7)).toNat * 2 ^ 64 = nd.toNat % 2 ^ 121 ∧
    (((nodeLo1 nd <<< 7) >>> 7)).toNat < 2 ^ 57 := by
  have h129 : nd.toNat < 2 ^ 129 := nd.isLt
  have hlo0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by
    unfold nodeLo0; simp [BitVec.extractLsb'_toNat]
  have hlo1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 % 2 ^ 64 := by
    unfold nodeLo1; simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hhi : nodeHiBit nd = nd.toNat / 2 ^ 128 := by
    unfold nodeHiBit
    have hq2 : nd.toNat / 2 ^ 128 < 2 := Nat.div_lt_of_lt_mul (by
      have : (2 : Nat) ^ 128 * 2 = 2 ^ 129 := by rw [← pow_succ]
      linarith)
    have hbit : nd.getLsbD 128 = decide (nd.toNat / 2 ^ 128 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rcases (show nd.toNat / 2 ^ 128 = 0 ∨ nd.toNat / 2 ^ 128 = 1 by omega) with h | h <;> (rw [h]; rfl)
    rw [hbit]
    rcases (show nd.toNat / 2 ^ 128 = 0 ∨ nd.toNat / 2 ^ 128 = 1 by omega) with h | h <;> (rw [h]; rfl)
  have hsh : (((nodeLo1 nd <<< 7) >>> 7)).toNat = (nodeLo1 nd).toNat % 2 ^ 57 := by
    simpa using bv_shl_shr_toNat (nodeLo1 nd) 7 (by decide)
  have hmod57 : (nodeLo1 nd).toNat % 2 ^ 57 = nd.toNat / 2 ^ 64 % 2 ^ 57 := by
    rw [hlo1]; exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))
  refine ⟨?_, ?_, by rw [hsh]; exact Nat.mod_lt _ (by decide)⟩
  · have hlo1_div : (nodeLo1 nd >>> 57) = BitVec.ofNat 64 ((nodeLo1 nd).toNat / 2 ^ 57) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (nodeLo1 nd).isLt)]
    have hlo1_lt7 : (nodeLo1 nd).toNat / 2 ^ 57 < 2 ^ 7 :=
      Nat.div_lt_of_lt_mul (by
        have h := (nodeLo1 nd).isLt
        have : (2 : Nat) ^ 57 * 2 ^ 7 = 2 ^ 64 := by rw [← pow_add]
        linarith)
    have hhi_lt2 : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide
    rw [hlo1_div, bv_or_shift_eq_add hlo1_lt7 (by decide) (by omega : nodeHiBit nd * 2 ^ 7 < 2 ^ 64)]
    congr 1
    rw [hlo1, hhi]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have h121 : (2 : Nat) ^ 121 = 2 ^ 64 * 2 ^ 57 := by rw [← pow_add]
    have h64_57 : (2 : Nat) ^ 64 = 2 ^ 57 * 2 ^ 7 := by rw [← pow_add]
    rw [h128, h121, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    set q := nd.toNat / 2 ^ 64
    have hsplit : q = q % 2 ^ 64 + 2 ^ 57 * (2 ^ 7 * (q / 2 ^ 64)) := by
      have h := Nat.mod_add_div q (2 ^ 64)
      rw [h64_57, Nat.mul_assoc] at h; exact h.symm
    conv_rhs => rw [hsplit, Nat.add_mul_div_left _ _ (by positivity)]
    rw [Nat.mul_comm (2 ^ 7)]
  · rw [hlo0, hsh, hmod57, show (121 : Nat) = 64 + 57 from rfl, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ 64)]

theorem stage1_loop_run {im : Image} {base : Word}
    (hcBody : CodeAt im (base + BitVec.ofNat 64 (4 * 14)) seg1_body)
    (hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 24)) [callAt 24 IDX_EMIT_PAIR])
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 25)) seg1_tail)
    (hlp : HelpersAt im base)
    (p : ParsedSig) :
    ∀ (rem : Nat) (idx : Nat) (_hsum : idx + (rem + 1) = 133) (N : Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 14) →
      s.getReg .x13 = BitVec.ofNat 64 (slotA idx) →
      s.getReg .x14 = 0x1a20#64 →
      s.getReg .x28 = 0x30a0#64 →
      s.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx)) →
      BitBuf s (OFF_CHAIN + 121 * idx) N →
      (∀ k < OFF_CHAIN + 121 * idx, N.testBit k = (encodeSig p).getLsbD k) →
      (∀ i, idx ≤ i → i < 133 → NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)) →
      ∃ t steps N', steps ≤ 33 * (rem + 1) ∧ Steps im s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG2) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x13 = 0x30a0#64 ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * 143)] s t ∧
        BitBuf t OFF_TOP N' ∧
        (∀ k < OFF_TOP, N'.testBit k = (encodeSig p).getLsbD k) ∧
        (∀ i, idx ≤ i → i < 133 →
          t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + i))) =
            BitVec.ofNat 64 ((p.chainLike i).toNat / 2 ^ 121)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum N s hpc hx13 hx14 hx28 hx29 hbuf hbits hchains
    have hidx : idx = 132 := by omega
    subst hidx
    have hnd := hchains 132 le_rfl (by decide)
    have hwc := wire_consts
    have hsl_toNat : (BitVec.ofNat 64 (slotA 132)).toNat = slotA 132 := bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hsl8 : (BitVec.ofNat 64 (slotA 132) + 8#64).toNat = slotA 132 + 8 := by decide
    have hsl16 : (BitVec.ofNat 64 (slotA 132) + 16#64).toNat = slotA 132 + 16 := by decide
    have hdig_toNat : (BitVec.ofNat 64 (0x1a20 + 8 * (10 + 132))).toNat = 0x1a20 + 8 * (10 + 132) :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl1 : symSeg1Body.res.obligs s := by
      simp only [Result.obligs, symSeg1Body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx13, hx29, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]),
        accessValid_of_nat _ 8 (by rw [hsl16]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl16]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl8]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl8]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl_toNat]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl_toNat]; unfold slotA; omega)⟩
    have hst1 := symRun_reloc symSeg1Body indepSeg1Body hcBody s hpc hobl1
    set u := symSeg1Body.res.st.toState s
      (symSeg1Body.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12] s u := SymState.regsPreserved presSeg1Body s _
    have hmem1 : MemEqOutside [(0x1a20 + 8 * (10 + 132), 0x1a20 + 8 * 143)] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1a20 + 8 * (10 + 132), 0x1a20 + 8 * 143) (by simp)
      simp only [symSeg1Body.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx29, BitVec.add_zero, hdig_toNat] at this; omega
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [hu, SymState.toState_pc, symSeg1Body.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 14)) _ _ (by decide)
    obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := node_split121 (p.chainLike 132)
    have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + 132))) =
        BitVec.ofNat 64 ((p.chainLike 132).toNat / 2 ^ 121) := by
      simp only [hu, SymState.toState_getMem, symSeg1Body.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hx29, BitVec.add_zero, ↓reduceIte,
        hnd.2.1, hnd.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
        show (7#64 : Word).toNat % 64 = 7 from rfl, hhi_eq]
    have hst2 := step_callAt (cur := 24) (tgt := IDX_EMIT_PAIR) (by decide) (.inr ⟨by decide, by decide⟩) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 25))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf1 : BitBuf v (OFF_CHAIN + 121 * 132) N :=
      (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).of_frame
        (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
        (OFF_CHAIN + 121 * 132) N 57 hbuf1 (by decide) (by decide) (by decide)
        (nodeLo0 (p.chainLike 132)) ((nodeLo1 (p.chainLike 132) <<< 7) >>> 7) hlo_lt
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.1])
        (by rw [hreg2 .x11 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.2.1])
        (by rw [hreg2 .x12 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 25) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 25 (by decide)
    have hw13 : w.getReg .x13 = BitVec.ofNat 64 (slotA 132) := by
      rw [hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
    have hw28 : w.getReg .x28 = 0x30a0#64 := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw29 : w.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (10 + 132)) := by
      rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
    have hobl4 : symSeg1Tail.res.obligs w := by simp [Result.obligs, symSeg1Tail.res, Oblig.all]
    have hst4 := symRun_reloc symSeg1Tail indepSeg1Tail hcTail w hwpc' hobl4
    set t := symSeg1Tail.res.st.toState w
      (symSeg1Tail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with ht
    have hreg4 : RegsPreserved [.x13, .x29] w t := SymState.regsPreserved presSeg1Tail w _
    have hmem4 : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd32 : BitVec.ofNat 64 (slotA 132) + 32#64 = 0x30a0#64 := by decide
    have hultF : (0x30a0#64 : Word).ult 0x30a0#64 = false := by decide
    have hP_eq : OFF_CHAIN + 121 * 132 + 64 + 57 = OFF_TOP := by decide
    rw [hlo_eq, hP_eq] at hbuf3
    refine ⟨t, 10 + 1 + k3 + 3, N + (p.chainLike 132).toNat % 2 ^ 121 * 2 ^ (OFF_CHAIN + 121 * 132), by omega,
      (((Steps.of_eq hst1 (by simp [symSeg1Body.res]) (by simp [symSeg1Body.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg1Tail.res]) (by simp [symSeg1Tail.res])),
      by simp only [ht, SymState.toState_pc, symSeg1Tail.res, E.eval, BinOp.eval, CmpOp.eval,
           hw13, hw28, hadd32, hultF, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * 25)) _ _ (by decide),
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
        hreg4 (fun _ h => h) (by decide),
      by simp [ht, symSeg1Tail.res, RegFile.get, E.eval, BinOp.eval, hw13, hadd32],
      by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14],
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))]
        exact hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp)),
      hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h),
      ?_, ?_⟩
    · intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < OFF_CHAIN + 121 * 132
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        have hklt : k - (OFF_CHAIN + 121 * 132) < 121 := by omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by omega)]
        rw [if_neg (by omega), if_pos hk]
        have hq : (k - OFF_CHAIN) / 121 = 132 := by omega
        have hr : (k - OFF_CHAIN) % 121 = k - (OFF_CHAIN + 121 * 132) := by omega
        rw [hq, hr, BitVec.getLsbD]
    · intro i hi1 hi2
      have hi : i = 132 := by omega
      subst hi
      rw [hmem4, hmem3 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        right; rw [hdig_toNat]; omega)]
      exact hudig
  | succ rem' ih =>
    intro idx hsum N s hpc hx13 hx14 hx28 hx29 hbuf hbits hchains
    have hwc := wire_consts
    have hidx_lt : idx < 132 := by omega
    have hnd := hchains idx le_rfl (by omega)
    have hsl_toNat : (BitVec.ofNat 64 (slotA idx)).toNat = slotA idx := bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hsl8 : (BitVec.ofNat 64 (slotA idx) + 8#64).toNat = slotA idx + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hsl16 : (BitVec.ofNat 64 (slotA idx) + 16#64).toNat = slotA idx + 16 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hdig_toNat : (BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx))).toNat = 0x1a20 + 8 * (10 + idx) :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl1 : symSeg1Body.res.obligs s := by
      simp only [Result.obligs, symSeg1Body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx13, hx29, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega),
        accessValid_of_nat _ 8 (by rw [hsl16]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl16]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl8]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl8]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl_toNat]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl_toNat]; unfold slotA; omega)⟩
    have hst1 := symRun_reloc symSeg1Body indepSeg1Body hcBody s hpc hobl1
    set u := symSeg1Body.res.st.toState s
      (symSeg1Body.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12] s u := SymState.regsPreserved presSeg1Body s _
    have hmem1 : MemEqOutside [(0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * (10 + idx + 1))] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * (10 + idx + 1)) (by simp)
      simp only [symSeg1Body.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx29, BitVec.add_zero, hdig_toNat] at this; omega
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [hu, SymState.toState_pc, symSeg1Body.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 14)) _ _ (by decide)
    obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := node_split121 (p.chainLike idx)
    have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx))) =
        BitVec.ofNat 64 ((p.chainLike idx).toNat / 2 ^ 121) := by
      simp only [hu, SymState.toState_getMem, symSeg1Body.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hx29, BitVec.add_zero, ↓reduceIte,
        hnd.2.1, hnd.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
        show (7#64 : Word).toNat % 64 = 7 from rfl, hhi_eq]
    have hst2 := step_callAt (cur := 24) (tgt := IDX_EMIT_PAIR) (by decide) (.inr ⟨by decide, by decide⟩) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 25))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf1 : BitBuf v (OFF_CHAIN + 121 * idx) N :=
      (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).of_frame
        (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
        (OFF_CHAIN + 121 * idx) N 57 hbuf1 (by decide) (by decide) (by omega)
        (nodeLo0 (p.chainLike idx)) ((nodeLo1 (p.chainLike idx) <<< 7) >>> 7) hlo_lt
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.1])
        (by rw [hreg2 .x11 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.2.1])
        (by rw [hreg2 .x12 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 25) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 25 (by decide)
    have hw13 : w.getReg .x13 = BitVec.ofNat 64 (slotA idx) := by
      rw [hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
    have hw28 : w.getReg .x28 = 0x30a0#64 := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw29 : w.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx)) := by
      rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
    have hobl4 : symSeg1Tail.res.obligs w := by simp [Result.obligs, symSeg1Tail.res, Oblig.all]
    have hst4 := symRun_reloc symSeg1Tail indepSeg1Tail hcTail w hwpc' hobl4
    set s' := symSeg1Tail.res.st.toState w
      (symSeg1Tail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs'
    have hreg4 : RegsPreserved [.x13, .x29] w s' := SymState.regsPreserved presSeg1Tail w _
    have hmem4 : ∀ a, s'.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd32 : BitVec.ofNat 64 (slotA idx) + 32#64 = BitVec.ofNat 64 (slotA (idx + 1)) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]; congr 1
    have hadd8 : BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx)) + 8#64 =
        BitVec.ofNat 64 (0x1a20 + 8 * (10 + (idx + 1))) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (slotA (idx + 1))).ult 0x30a0#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by unfold slotA; omega),
        show (0x30a0#64 : Word).toNat = 0x30a0 from rfl, decide_eq_true (by unfold slotA; omega)]
    have hs'pc : s'.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [hs', SymState.toState_pc, symSeg1Tail.res, E.eval, BinOp.eval, CmpOp.eval,
        hw13, hw28, hadd32, hultT, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 25)) _ _ (by decide)
    set N1 := N + (p.chainLike idx).toNat % 2 ^ 121 * 2 ^ (OFF_CHAIN + 121 * idx)
    have hbuf3' : BitBuf s' (OFF_CHAIN + 121 * (idx + 1)) N1 := by
      rw [hlo_eq, show OFF_CHAIN + 121 * idx + 64 + 57 = OFF_CHAIN + 121 * (idx + 1) by omega] at hbuf3
      exact hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h)
    have hbits1 : ∀ k < OFF_CHAIN + 121 * (idx + 1), N1.testBit k = (encodeSig p).getLsbD k := by
      intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < OFF_CHAIN + 121 * idx
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        have hklt : k - (OFF_CHAIN + 121 * idx) < 121 := by omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by omega)]
        rw [if_neg (by omega), if_pos (by omega)]
        have hq : (k - OFF_CHAIN) / 121 = idx := by omega
        have hr : (k - OFF_CHAIN) % 121 = k - (OFF_CHAIN + 121 * idx) := by omega
        rw [hq, hr, BitVec.getLsbD]
    have hmem_step : MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * (10 + idx + 1))] s s' :=
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))]
        exact hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))
    have hchains' : ∀ i, idx + 1 ≤ i → i < 133 → NodeAt s' (BitVec.ofNat 64 (slotA i)) (p.chainLike i) := by
      intro i hi1 hi2
      exact (hchains i (by omega) hi2).of_memEqOutside hmem_step
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (slotA i) + 8#64).toNat = slotA i + 8 := by
            rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
          rcases hr with rfl | rfl <;> (right; rw [ha]; unfold slotA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (slotA i) + 16#64).toNat = slotA i + 16 := by
            rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
          rcases hr with rfl | rfl <;> (right; rw [ha]; unfold slotA; omega))
    obtain ⟨t, st_tail, N', hst_tail_le, hst_tail, htpc, hreg_tail, ht13, ht14, hmem_tail, hbuf_tail, hbits_tail, hdigs_tail⟩ :=
      ih (idx + 1) (by omega) N1 s' hs'pc
        (by simp [hs', symSeg1Tail.res, RegFile.get, E.eval, BinOp.eval, hw13, hadd32])
        (by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14])
        (by rw [hreg4 .x28 (by decide), hw28])
        (by simp [hs', symSeg1Tail.res, RegFile.get, E.eval, BinOp.eval, hw29, hadd8])
        hbuf3' hbits1 hchains'
    have hreg_step : RegsPreserved leafClob s s' :=
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
        hreg4 (fun _ h => h) (by decide)
    refine ⟨t, 10 + 1 + k3 + 3 + st_tail, N', by omega,
      ((((Steps.of_eq hst1 (by simp [symSeg1Body.res]) (by simp [symSeg1Body.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg1Tail.res]) (by simp [symSeg1Tail.res]))).trans hst_tail,
      htpc, hreg_step.trans hreg_tail (fun _ h => h) (fun _ h => h), ht13, ht14, ?_, hbuf_tail, hbits_tail, ?_⟩
    · refine (hmem_step.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * 143) (by simp); omega)).trans
        (hmem_tail.mono (fun a ha r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha _ (by simp)
          · have h0 := ha (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * 143) (by simp); omega))
    · intro i hi1 hi2
      by_cases hieq : i = idx
      · subst hieq
        rw [hmem_tail _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · right; rw [hdig_toNat]; omega
          · left; rw [hdig_toNat]; omega)]
        rw [hmem4, hmem3 _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          right; rw [hdig_toNat]; omega)]
        exact hudig
      · exact hdigs_tail i (by omega) hi2

theorem stage1_run {im : Image} {base : Word}
    (hc1 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG1)) seg1) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG1))
    (p : ParsedSig) (nds : List Node)
    (hpm : PackMem s p nds)
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hbuf : BitBuf s OFF_CHAIN p.r.toNat) :
    ∃ t steps N, steps ≤ 4393 ∧ Steps im s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG2) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x13 = 0x30a0#64 ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a70, 0x1e98)] s t ∧
      BitBuf t OFF_TOP N ∧
      (∀ k < OFF_TOP, N.testBit k = (encodeSig p).getLsbD k) ∧
      (∀ i < 133, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + i))) =
        BitVec.ofNat 64 ((p.chainLike i).toNat / 2 ^ 121)) := by
  unfold seg1 at hc1
  obtain ⟨hcA, hcTail⟩ := CodeAt.split hc1 (len := 15) rfl
  obtain ⟨hcB, hcCall⟩ := CodeAt.split hcA (len := 14) rfl
  obtain ⟨hcInit, hcBody⟩ := CodeAt.split hcB (len := 4) rfl
  have hobl1 : symSeg1Init.res.obligs s := by simp [Result.obligs, symSeg1Init.res, Oblig.all]
  have hst1 := symRun_reloc symSeg1Init indepSeg1Init hcInit s hpc hobl1
  set u := symSeg1Init.res.st.toState s
    (symSeg1Init.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG1)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x13, .x28, .x29] s u := SymState.regsPreserved presSeg1Init s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, symSeg1Init.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG1)) _ _ (by decide)
  have hbits0 : ∀ k < OFF_CHAIN + 121 * 0, p.r.toNat.testBit k = (encodeSig p).getLsbD k := by
    intro k hk
    have hwc := wire_consts
    unfold encodeSig
    rw [ofBits_getLsbD _ _ _ (by omega), if_pos (by omega), BitVec.getLsbD]
  obtain ⟨t, st2, N, hst2_le, hst2, htpc, hreg2, ht13, ht14, hmem2, hbuf2, hbits2, hdigs2⟩ :=
    stage1_loop_run hcBody hcCall hcTail hlp p 132 0 (by decide) p.r.toNat u hupc
      (by simp [hu, symSeg1Init.res, RegFile.get, E.eval]; rfl)
      (by rw [hreg1 .x14 (by decide), hx14])
      (by simp [hu, symSeg1Init.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symSeg1Init.res, RegFile.get, E.eval, BinOp.eval, hx14])
      (hbuf.of_frame (rs := []) (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide))
        (fun a _ => hmem1 a) (fun _ h => by cases h))
      hbits0
      (fun i _ hi => (hpm.chains i hi).of_memEqOutside (ranges := []) (fun a _ => hmem1 a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
  exact ⟨t, 4 + st2, N, by omega,
    (Steps.of_eq hst1 (by simp [symSeg1Init.res]) (by simp [symSeg1Init.res])).trans hst2,
    htpc, hreg1.trans hreg2 (by decide) (fun _ h => h), ht13, ht14,
    fun a ha => (hmem2 a ha).trans (hmem1 a), hbuf2, hbits2, fun i hi => hdigs2 i (Nat.zero_le _) hi⟩

shrincs_block symSeg2Top := symRun {} seg2_top 0x1000#64 16
private theorem indepSeg2Top : allPcIndep seg2_top = true := rfl
private theorem presSeg2Top : regFilePreserved [.x6, .x10, .x11, .x12, .x29] symSeg2Top.res.st.regs = true := rfl

shrincs_block symSeg2CInit := symRun {} seg2_cinit 0x1000#64 8
private theorem indepSeg2CInit : allPcIndep seg2_cinit = true := rfl
private theorem presSeg2CInit : regFilePreserved [.x28, .x29, .x30] symSeg2CInit.res.st.regs = true := rfl

shrincs_block symSeg2CBody := symRun {} seg2_cbody 0x1000#64 16
private theorem indepSeg2CBody : allPcIndep seg2_cbody = true := rfl
private theorem presSeg2CBody : regFilePreserved [.x6, .x10, .x11, .x12] symSeg2CBody.res.st.regs = true := rfl

shrincs_block symSeg2CTail := symRun {} seg2_ctail 0x1000#64 8
private theorem indepSeg2CTail : allPcIndep seg2_ctail = true := rfl
private theorem presSeg2CTail : regFilePreserved [.x29, .x30] symSeg2CTail.res.st.regs = true := rfl

theorem w2_split {x wh : Nat} (hx : x < 2 ^ 128) (hwh1 : 1 ≤ wh) (hwh2 : wh < 64) :
    (BitVec.ofNat 64 (x / 2 ^ 64) >>> wh) = BitVec.ofNat 64 (x / 2 ^ (64 + wh)) ∧
    (BitVec.ofNat 64 x).toNat + (((BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh))).toNat * 2 ^ 64 =
      x % 2 ^ (64 + wh) ∧
    (((BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh))).toNat < 2 ^ wh := by
  have hhi_lt : x / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← pow_add]
    linarith)
  have hsh : (((BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh))).toNat =
      (x / 2 ^ 64) % 2 ^ wh := by
    rw [bv_shl_shr_toNat _ (64 - wh) (by omega), bv_ofNat_toNat_of_lt hhi_lt,
      show 64 - (64 - wh) = wh by omega]
  refine ⟨?_, ?_, by rw [hsh]; exact Nat.mod_lt _ (by positivity)⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hhi_lt, Nat.shiftRight_eq_div_pow,
      pow_add, ← Nat.div_div_eq_div_mul,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt)]
  · rw [BitVec.toNat_ofNat, hsh, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ 64)]

theorem stage2_cloop_run {im : Image} {base : Word}
    (hcBody : CodeAt im (base + BitVec.ofNat 64 (4 * 40)) seg2_cbody)
    (hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 47)) [callAt 47 IDX_EMIT_PAIR])
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 48)) seg2_ctail)
    (hlp : HelpersAt im base)
    (p : ParsedSig) (hcar_lt : ∀ l < 4, p.carried l < 2 ^ 128) :
    ∀ (rem : Nat) (l : Nat) (_hsum : l + (rem + 1) = 4) (N : Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 40) →
      s.getReg .x13 = 0x30a0#64 →
      s.getReg .x14 = 0x1a20#64 →
      s.getReg .x28 = 0x10e0#64 →
      s.getReg .x29 = BitVec.ofNat 64 (0x10a0 + 16 * l) →
      s.getReg .x30 = BitVec.ofNat 64 (0x1a20 + 8 * (6 + l)) →
      BitBuf s (OFF_CARRY + AUTH0_LO * l) N →
      (∀ k < OFF_CARRY + AUTH0_LO * l, N.testBit k = (encodeSig p).getLsbD k) →
      (∀ c, l ≤ c → c < 4 → W2At s (BitVec.ofNat 64 (0x10a0 + 16 * c)) (p.carried c)) →
      ∃ t steps N', steps ≤ 30 * (rem + 1) ∧ Steps im s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x13 = 0x30a0#64 ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (6 + l), 0x1a20 + 8 * 10)] s t ∧
        BitBuf t OFF_STREAM N' ∧
        (∀ k < OFF_STREAM, N'.testBit k = (encodeSig p).getLsbD k) ∧
        (∀ c, l ≤ c → c < 4 →
          t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (6 + c))) =
            BitVec.ofNat 64 (p.carried c / 2 ^ AUTH0_LO)) := by
  intro rem
  induction rem with
  | zero =>
    intro l hsum N s hpc hx13 hx14 hx28 hx29 hx30 hbuf hbits hcar
    have hwc := wire_consts
    have hl3 : l = 3 := by omega
    subst hl3
    have hw2 := hcar 3 le_rfl (by decide)
    have hsrc0 : (BitVec.ofNat 64 (0x10a0 + 16 * 3)).toNat = 0x10d0 := rfl
    have hsrc8 : (BitVec.ofNat 64 (0x10a0 + 16 * 3) + 8#64).toNat = 0x10d8 := rfl
    have hdig : (BitVec.ofNat 64 (0x1a20 + 8 * (6 + 3))).toNat = 0x1a68 := rfl
    have hobl1 : symSeg2CBody.res.obligs s := by
      simp only [Result.obligs, symSeg2CBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx29, hx30, BitVec.add_zero, and_true]
      exact ⟨by decide, by decide, by decide⟩
    have hst1 := symRun_reloc symSeg2CBody indepSeg2CBody hcBody s hpc hobl1
    set u := symSeg2CBody.res.st.toState s
      (symSeg2CBody.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x6, .x10, .x11, .x12] s u := SymState.regsPreserved presSeg2CBody s _
    have hmem1 : MemEqOutside [(0x1a68, 0x1a70)] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1a68, 0x1a70) (by simp)
      simp only [symSeg2CBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx30, BitVec.add_zero, hdig] at this; omega
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 47) := by
      simp only [hu, SymState.toState_pc, symSeg2CBody.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 40)) _ _ (by decide)
    obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := w2_split (hcar_lt 3 (by decide)) (wh := 41) (by decide) (by decide)
    have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (6 + 3))) =
        BitVec.ofNat 64 (p.carried 3 / 2 ^ AUTH0_LO) := by
      simp only [hu, SymState.toState_getMem, symSeg2CBody.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx29, hx30, BitVec.add_zero, ↓reduceIte,
        hw2.2, show (41#64 : Word).toNat % 64 = 41 from rfl, hhi_eq]
    have hst2 := step_callAt (cur := 47) (tgt := IDX_EMIT_PAIR) (by decide) (.inr ⟨by decide, by decide⟩) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 48))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf1 : BitBuf v (OFF_CARRY + AUTH0_LO * 3) N :=
      (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).of_frame
        (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
        (OFF_CARRY + AUTH0_LO * 3) N 41 hbuf1 (by decide) (by decide) (by decide)
        (BitVec.ofNat 64 (p.carried 3)) ((BitVec.ofNat 64 (p.carried 3 / 2 ^ 64) <<< 23) >>> 23) hlo_lt
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg2CBody.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx29, hw2.1])
        (by rw [hreg2 .x11 (by decide)]
            simp only [hu, SymState.toState_getReg, symSeg2CBody.res, RegFile.get, E.eval,
              BinOp.eval, UnOp.eval, LoadKind.fromWord, hx29,
              show (23#64 : Word).toNat % 64 = 23 from rfl]
            rw [hw2.2])
        (by rw [hreg2 .x12 (by decide)]; simp [hu, symSeg2CBody.res, RegFile.get, E.eval])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 48) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 48 (by decide)
    have hw28 : w.getReg .x28 = 0x10e0#64 := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw29 : w.getReg .x29 = BitVec.ofNat 64 (0x10a0 + 16 * 3) := by
      rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
    have hobl4 : symSeg2CTail.res.obligs w := by simp [Result.obligs, symSeg2CTail.res, Oblig.all]
    have hst4 := symRun_reloc symSeg2CTail indepSeg2CTail hcTail w hwpc' hobl4
    set t := symSeg2CTail.res.st.toState w
      (symSeg2CTail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with ht
    have hreg4 : RegsPreserved [.x29, .x30] w t := SymState.regsPreserved presSeg2CTail w _
    have hmem4 : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd16 : BitVec.ofNat 64 (0x10a0 + 16 * 3) + 16#64 = 0x10e0#64 := by decide
    have hultF : (0x10e0#64 : Word).ult 0x10e0#64 = false := by decide
    rw [show (64 - 41 : Nat) = 23 from rfl] at hlo_eq
    rw [hlo_eq, show OFF_CARRY + AUTH0_LO * 3 + 64 + 41 = OFF_STREAM from by decide] at hbuf3
    refine ⟨t, 7 + 1 + k3 + 3, N + p.carried 3 % 2 ^ AUTH0_LO * 2 ^ (OFF_CARRY + AUTH0_LO * 3), by omega,
      (((Steps.of_eq hst1 (by simp [symSeg2CBody.res]) (by simp [symSeg2CBody.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg2CTail.res]) (by simp [symSeg2CTail.res])),
      by simp only [ht, SymState.toState_pc, symSeg2CTail.res, E.eval, BinOp.eval, CmpOp.eval,
           hw28, hw29, hadd16, hultF, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * 48)) _ _ (by decide),
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
        hreg4 (fun _ h => h) (by decide),
      by rw [hreg4 .x13 (by decide), hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13],
      by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14],
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))]
        exact hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp)),
      hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h),
      ?_, ?_⟩
    · intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < OFF_CARRY + AUTH0_LO * 3
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        have hklt : k - (OFF_CARRY + AUTH0_LO * 3) < 105 := by omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk]
        have hq : (k - OFF_CARRY) / AUTH0_LO = 3 := by
          rw [hwc.2.2.2.1, hwc.2.2.2.2.2.2.1] at *; omega
        have hr : (k - OFF_CARRY) % AUTH0_LO = k - (OFF_CARRY + AUTH0_LO * 3) := by
          rw [hwc.2.2.2.1, hwc.2.2.2.2.2.2.1] at *; omega
        rw [hq, hr]
    · intro c hc1 hc2
      have hc : c = 3 := by omega
      subst hc
      rw [hmem4, hmem3 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        right; rw [hdig]; omega)]
      exact hudig
  | succ rem' ih =>
    intro l hsum N s hpc hx13 hx14 hx28 hx29 hx30 hbuf hbits hcar
    have hwc := wire_consts
    have hl_lt : l < 3 := by omega
    have hw2 := hcar l le_rfl (by omega)
    have hsrc0 : (BitVec.ofNat 64 (0x10a0 + 16 * l)).toNat = 0x10a0 + 16 * l := bv_ofNat_toNat_of_lt (by omega)
    have hsrc8 : (BitVec.ofNat 64 (0x10a0 + 16 * l) + 8#64).toNat = 0x10a0 + 16 * l + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
    have hdig : (BitVec.ofNat 64 (0x1a20 + 8 * (6 + l))).toNat = 0x1a20 + 8 * (6 + l) := bv_ofNat_toNat_of_lt (by omega)
    have hobl1 : symSeg2CBody.res.obligs s := by
      simp only [Result.obligs, symSeg2CBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx29, hx30, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hdig]; unfold MEMORY_BYTES; omega) (by rw [hdig]; omega),
        accessValid_of_nat _ 8 (by rw [hsrc8]; unfold MEMORY_BYTES; omega) (by rw [hsrc8]; omega),
        accessValid_of_nat _ 8 (by rw [hsrc0]; unfold MEMORY_BYTES; omega) (by rw [hsrc0]; omega)⟩
    have hst1 := symRun_reloc symSeg2CBody indepSeg2CBody hcBody s hpc hobl1
    set u := symSeg2CBody.res.st.toState s
      (symSeg2CBody.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x6, .x10, .x11, .x12] s u := SymState.regsPreserved presSeg2CBody s _
    have hmem1 : MemEqOutside [(0x1a20 + 8 * (6 + l), 0x1a20 + 8 * (6 + l + 1))] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1a20 + 8 * (6 + l), 0x1a20 + 8 * (6 + l + 1)) (by simp)
      simp only [symSeg2CBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx30, BitVec.add_zero, hdig] at this; omega
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 47) := by
      simp only [hu, SymState.toState_pc, symSeg2CBody.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 40)) _ _ (by decide)
    obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := w2_split (hcar_lt l (by omega)) (wh := 41) (by decide) (by decide)
    have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (6 + l))) =
        BitVec.ofNat 64 (p.carried l / 2 ^ AUTH0_LO) := by
      simp only [hu, SymState.toState_getMem, symSeg2CBody.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx29, hx30, BitVec.add_zero, ↓reduceIte,
        hw2.2, show (41#64 : Word).toNat % 64 = 41 from rfl, hhi_eq]
    have hst2 := step_callAt (cur := 47) (tgt := IDX_EMIT_PAIR) (by decide) (.inr ⟨by decide, by decide⟩) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 48))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf1 : BitBuf v (OFF_CARRY + AUTH0_LO * l) N :=
      (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).of_frame
        (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
        (OFF_CARRY + AUTH0_LO * l) N 41 hbuf1 (by decide) (by decide)
        (by rw [hwc.2.2.2.1, hwc.2.2.2.2.2.2.1]; omega)
        (BitVec.ofNat 64 (p.carried l)) ((BitVec.ofNat 64 (p.carried l / 2 ^ 64) <<< 23) >>> 23) hlo_lt
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg2CBody.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx29, hw2.1])
        (by rw [hreg2 .x11 (by decide)]
            simp only [hu, SymState.toState_getReg, symSeg2CBody.res, RegFile.get, E.eval,
              BinOp.eval, UnOp.eval, LoadKind.fromWord, hx29,
              show (23#64 : Word).toNat % 64 = 23 from rfl]
            rw [hw2.2])
        (by rw [hreg2 .x12 (by decide)]; simp [hu, symSeg2CBody.res, RegFile.get, E.eval])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 48) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 48 (by decide)
    have hw28 : w.getReg .x28 = 0x10e0#64 := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw29 : w.getReg .x29 = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
      rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
    have hw30 : w.getReg .x30 = BitVec.ofNat 64 (0x1a20 + 8 * (6 + l)) := by
      rw [hreg3 .x30 (by decide), hreg2 .x30 (by decide), hreg1 .x30 (by decide), hx30]
    have hobl4 : symSeg2CTail.res.obligs w := by simp [Result.obligs, symSeg2CTail.res, Oblig.all]
    have hst4 := symRun_reloc symSeg2CTail indepSeg2CTail hcTail w hwpc' hobl4
    set s' := symSeg2CTail.res.st.toState w
      (symSeg2CTail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with hs'
    have hreg4 : RegsPreserved [.x29, .x30] w s' := SymState.regsPreserved presSeg2CTail w _
    have hmem4 : ∀ a, s'.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd16 : BitVec.ofNat 64 (0x10a0 + 16 * l) + 16#64 = BitVec.ofNat 64 (0x10a0 + 16 * (l + 1)) := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 1
    have hadd8 : BitVec.ofNat 64 (0x1a20 + 8 * (6 + l)) + 8#64 =
        BitVec.ofNat 64 (0x1a20 + 8 * (6 + (l + 1))) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (0x10a0 + 16 * (l + 1))).ult 0x10e0#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (0x10e0#64 : Word).toNat = 0x10e0 from rfl,
        decide_eq_true (by omega)]
    have hs'pc : s'.pc = base + BitVec.ofNat 64 (4 * 40) := by
      simp only [hs', SymState.toState_pc, symSeg2CTail.res, E.eval, BinOp.eval, CmpOp.eval,
        hw28, hw29, hadd16, hultT, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 48)) _ _ (by decide)
    rw [show (64 - 41 : Nat) = 23 from rfl] at hlo_eq
    set N1 := N + p.carried l % 2 ^ AUTH0_LO * 2 ^ (OFF_CARRY + AUTH0_LO * l)
    have hbuf3' : BitBuf s' (OFF_CARRY + AUTH0_LO * (l + 1)) N1 := by
      rw [hlo_eq, show OFF_CARRY + AUTH0_LO * l + 64 + 41 = OFF_CARRY + AUTH0_LO * (l + 1) by
        rw [hwc.2.2.2.1, hwc.2.2.2.2.2.2.1]; omega] at hbuf3
      exact hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h)
    have hbits1 : ∀ k < OFF_CARRY + AUTH0_LO * (l + 1), N1.testBit k = (encodeSig p).getLsbD k := by
      intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < OFF_CARRY + AUTH0_LO * l
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        rcases hwc with ⟨hSB, hOC, hOT, hOCar, hOS, hOSm, hA0, hNM, hStr⟩
        have hklt : k - (OFF_CARRY + AUTH0_LO * l) < AUTH0_LO := by
          simp only [hOCar, hA0] at hk hk1 ⊢; omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by simp only [hSB, hOCar, hA0] at hk ⊢; omega)]
        rw [if_neg (by simp only [hOC, hOCar, hA0] at hk1 ⊢; omega),
          if_neg (by simp only [hOT, hOCar, hA0] at hk1 ⊢; omega),
          if_neg (by simp only [hOCar, hA0] at hk1 ⊢; omega),
          if_pos (by simp only [hOCar, hOS, hA0] at hk ⊢; omega)]
        have hq : (k - OFF_CARRY) / AUTH0_LO = l := by
          simp only [hOCar, hA0] at hk hk1 ⊢; omega
        have hr : (k - OFF_CARRY) % AUTH0_LO = k - (OFF_CARRY + AUTH0_LO * l) := by
          simp only [hOCar, hA0] at hk hk1 ⊢; omega
        rw [hq, hr]
    have hmem_step : MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (6 + l), 0x1a20 + 8 * (6 + l + 1))] s s' :=
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))]
        exact hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))
    have hcar' : ∀ c, l + 1 ≤ c → c < 4 → W2At s' (BitVec.ofNat 64 (0x10a0 + 16 * c)) (p.carried c) := by
      intro c hc1 hc2
      have h0 := hcar c (by omega) hc2
      have ha0 : (BitVec.ofNat 64 (0x10a0 + 16 * c)).toNat = 0x10a0 + 16 * c := bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (BitVec.ofNat 64 (0x10a0 + 16 * c) + 8#64).toNat = 0x10a0 + 16 * c + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨(hmem_step _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · right; rw [ha0]; omega
          · left; rw [ha0]; omega)).trans h0.1,
        (hmem_step _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · right; rw [ha8]; omega
          · left; rw [ha8]; omega)).trans h0.2⟩
    obtain ⟨t, st_tail, N', hst_tail_le, hst_tail, htpc, hreg_tail, ht13, ht14, hmem_tail, hbuf_tail, hbits_tail, hdigs_tail⟩ :=
      ih (l + 1) (by omega) N1 s' hs'pc
        (by rw [hreg4 .x13 (by decide), hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13])
        (by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14])
        (by rw [hreg4 .x28 (by decide), hw28])
        (by simp [hs', symSeg2CTail.res, RegFile.get, E.eval, BinOp.eval, hw29, hadd16])
        (by simp [hs', symSeg2CTail.res, RegFile.get, E.eval, BinOp.eval, hw30, hadd8])
        hbuf3' hbits1 hcar'
    have hreg_step : RegsPreserved leafClob s s' :=
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
        hreg4 (fun _ h => h) (by decide)
    refine ⟨t, 7 + 1 + k3 + 3 + st_tail, N', by omega,
      ((((Steps.of_eq hst1 (by simp [symSeg2CBody.res]) (by simp [symSeg2CBody.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg2CTail.res]) (by simp [symSeg2CTail.res]))).trans hst_tail,
      htpc, hreg_step.trans hreg_tail (fun _ h => h) (fun _ h => h), ht13, ht14, ?_, hbuf_tail, hbits_tail, ?_⟩
    · refine (hmem_step.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1a20 + 8 * (6 + l), 0x1a20 + 8 * 10) (by simp); omega)).trans
        (hmem_tail.mono (fun a ha r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha _ (by simp)
          · have h0 := ha (0x1a20 + 8 * (6 + l), 0x1a20 + 8 * 10) (by simp); omega))
    · intro c hc1 hc2
      by_cases hceq : c = l
      · subst hceq
        rw [hmem_tail _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · right; rw [hdig]; omega
          · left; rw [hdig]; omega)]
        rw [hmem4, hmem3 _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          right; rw [hdig]; omega)]
        exact hudig
      · exact hdigs_tail c (by omega) hc2

theorem stage2_run {im : Image} {base : Word}
    (hc2 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG2)) seg2) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG2))
    (p : ParsedSig) (henc : Encodable p)
    (htop : W2At s ADDR_CARRY p.authTopRem)
    (hcar : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l))
    (hx13 : s.getReg .x13 = 0x30a0#64) (hx14 : s.getReg .x14 = 0x1a20#64)
    (N : Nat) (hbuf : BitBuf s OFF_TOP N)
    (hbits : ∀ k < OFF_TOP, N.testBit k = (encodeSig p).getLsbD k) :
    ∃ t steps N', steps ≤ 151 ∧ Steps im s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x13 = 0x30a0#64 ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a48, 0x1a70)] s t ∧
      BitBuf t OFF_STREAM N' ∧
      (∀ k < OFF_STREAM, N'.testBit k = (encodeSig p).getLsbD k) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * 5)) = BitVec.ofNat 64 (p.authTopRem / 2 ^ 80) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (6 + l))) =
        BitVec.ofNat 64 (p.carried l / 2 ^ AUTH0_LO)) := by
  have hwc := wire_consts
  unfold seg2 at hc2
  obtain ⟨h5, hcTail⟩ := CodeAt.split hc2 (len := 20) rfl
  obtain ⟨h4, hcCall2⟩ := CodeAt.split h5 (len := 19) rfl
  obtain ⟨h3, hcBody⟩ := CodeAt.split h4 (len := 12) rfl
  obtain ⟨h2, hcCInit⟩ := CodeAt.split h3 (len := 9) rfl
  obtain ⟨hcTop, hcCall1⟩ := CodeAt.split h2 (len := 8) rfl
  have hobl1 : symSeg2Top.res.obligs s := by
    simp [Result.obligs, symSeg2Top.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx14]
    decide
  have hst1 := symRun_reloc symSeg2Top indepSeg2Top hcTop s hpc hobl1
  set u := symSeg2Top.res.st.toState s
    (symSeg2Top.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG2)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x6, .x10, .x11, .x12, .x29] s u := SymState.regsPreserved presSeg2Top s _
  have hmem1 : MemEqOutside [(0x1a48, 0x1a50)] s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1a48, 0x1a50) (by simp)
    simp only [symSeg2Top.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, hx14] at this; change a.toNat = 0x1a48 at this; omega
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [hu, SymState.toState_pc, symSeg2Top.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG2)) _ _ (by decide)
  have htop_lt : p.authTopRem < 2 ^ 128 := lt_trans henc.2.2.1 (by decide +kernel)
  obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := w2_split htop_lt (wh := 16) (by decide) (by decide)
  have hudig5 : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * 5)) = BitVec.ofNat 64 (p.authTopRem / 2 ^ 80) := by
    simp only [hu, SymState.toState_getMem, symSeg2Top.res, memEval, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hx14]
    have hadd40 : (0x1a20#64 + 40#64 : Word) = BitVec.ofNat 64 (0x1a20 + 8 * 5) := rfl
    rw [hadd40, if_pos rfl, show (4248#64 : Word) = ADDR_CARRY + 8#64 from rfl,
      htop.2, show (16#64 : Word).toNat % 64 = 16 from rfl, hhi_eq]
  have hst2 := step_callAt (cur := 36) (tgt := IDX_EMIT_PAIR) (by decide) (.inr ⟨by decide, by decide⟩) hcCall1 u hupc
  set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 37))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
  have hreg2 : RegsPreserved [.x31] u v :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hbuf1 : BitBuf v OFF_TOP N :=
    (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).of_frame
      (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
      (fun _ _ => rfl) (fun _ h => by cases h)
  obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
    emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
      OFF_TOP N 16 hbuf1 (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 p.authTopRem) ((BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) <<< 48) >>> 48) hlo_lt
      (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg2Top.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord]; exact htop.1)
      (by rw [hreg2 .x11 (by decide)]
          simp only [hu, SymState.toState_getReg, symSeg2Top.res, RegFile.get, E.eval,
            BinOp.eval, UnOp.eval, LoadKind.fromWord, show (48#64 : Word).toNat % 64 = 48 from rfl]
          rw [show (4248#64 : Word) = ADDR_CARRY + 8#64 from rfl, htop.2])
      (by rw [hreg2 .x12 (by decide)]; simp [hu, symSeg2Top.res, RegFile.get, E.eval])
  have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 37) := by
    rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hcCInit (by decide) 37 (by decide)
  have hw14 : w.getReg .x14 = 0x1a20#64 := by
    rw [hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14]
  have hw29 : w.getReg .x29 = 0x1000#64 := by
    rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide)]
    simp [hu, symSeg2Top.res, RegFile.get, E.eval]
  have hobl4 : symSeg2CInit.res.obligs w := by simp [Result.obligs, symSeg2CInit.res, Oblig.all]
  have hst4 := symRun_reloc symSeg2CInit indepSeg2CInit hcCInit w hwpc' hobl4
  set w' := symSeg2CInit.res.st.toState w
    (symSeg2CInit.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 37)) - 0x1000#64)) with hw'
  have hreg4 : RegsPreserved [.x28, .x29, .x30] w w' := SymState.regsPreserved presSeg2CInit w _
  have hmem4 : ∀ a, w'.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have hw'pc : w'.pc = base + BitVec.ofNat 64 (4 * 40) := by
    simp only [hw', SymState.toState_pc, symSeg2CInit.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 37)) _ _ (by decide)
  rw [show (64 - 16 : Nat) = 48 from rfl] at hlo_eq
  set N1 := N + p.authTopRem % 2 ^ 80 * 2 ^ OFF_TOP
  have hbuf_c0 : BitBuf w' (OFF_CARRY + AUTH0_LO * 0) N1 := by
    rw [hlo_eq, show OFF_TOP + 64 + 16 = OFF_CARRY + AUTH0_LO * 0 from by decide] at hbuf3
    exact hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
      (fun a _ => hmem4 a) (fun _ h => by cases h)
  have hbits1 : ∀ k < OFF_CARRY + AUTH0_LO * 0, N1.testBit k = (encodeSig p).getLsbD k := by
    intro k hk
    rw [testBit_append hbuf.lt]
    by_cases hk1 : k < OFF_TOP
    · rw [if_pos hk1]; exact hbits k hk1
    · rw [if_neg hk1, Nat.testBit_mod_two_pow]
      have hklt : k - OFF_TOP < 80 := by omega
      rw [decide_eq_true hklt, Bool.true_and]
      unfold encodeSig
      rw [ofBits_getLsbD _ _ _ (by omega)]
      rw [if_neg (by omega), if_neg hk1, if_pos (by omega)]
  have hmem_top : MemEqOutside [(80, 80 + S_BYTES), (0x1a48, 0x1a50)] s w' :=
    fun a ha => by
      rw [hmem4 a, hmem3 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))]
      exact hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))
  have hcar_lt : ∀ l < 4, p.carried l < 2 ^ 128 := by
    intro l hl
    unfold ParsedSig.carried; rw [dif_pos hl]
    have hlt := henc.2.2.2.1 ⟨l, hl⟩
    have hrad : htAuth0HiRadix l * 2 ^ AUTH0_LO < 2 ^ 128 := by
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel
    exact lt_trans hlt hrad
  have hcar_w' : ∀ c, 0 ≤ c → c < 4 → W2At w' (BitVec.ofNat 64 (0x10a0 + 16 * c)) (p.carried c) := by
    intro c _ hc
    have h0 := hcar c hc
    have ha_eq : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * c) := by
      rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
    rw [ha_eq] at h0
    have ha0 : (BitVec.ofNat 64 (0x10a0 + 16 * c)).toNat = 0x10a0 + 16 * c := bv_ofNat_toNat_of_lt (by omega)
    have ha8 : (BitVec.ofNat 64 (0x10a0 + 16 * c) + 8#64).toNat = 0x10a0 + 16 * c + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
    exact ⟨(hmem_top _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · right; rw [ha0]; omega
        · left; rw [ha0]; omega)).trans h0.1,
      (hmem_top _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · right; rw [ha8]; omega
        · left; rw [ha8]; omega)).trans h0.2⟩
  obtain ⟨t, st5, N', hst5_le, hst5, htpc, hreg5, ht13, ht14, hmem5, hbuf5, hbits5, hdigs5⟩ :=
    stage2_cloop_run hcBody hcCall2 hcTail hlp p hcar_lt 3 0 (by decide) N1 w' hw'pc
      (by rw [hreg4 .x13 (by decide), hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13])
      (by rw [hreg4 .x14 (by decide), hw14])
      (by simp [hw', symSeg2CInit.res, RegFile.get, E.eval, BinOp.eval, hw29])
      (by simp [hw', symSeg2CInit.res, RegFile.get, E.eval, BinOp.eval, hw29])
      (by simp [hw', symSeg2CInit.res, RegFile.get, E.eval, BinOp.eval, hw14])
      hbuf_c0 hbits1 hcar_w'
  have hreg_pre : RegsPreserved leafClob s w' :=
    ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
      hreg4 (fun _ h => h) (by decide)
  refine ⟨t, 8 + 1 + k3 + 3 + st5, N', by omega,
    ((((Steps.of_eq hst1 (by simp [symSeg2Top.res]) (by simp [symSeg2Top.res])).trans hst2).trans
      hst3).trans (Steps.of_eq hst4 (by simp [symSeg2CInit.res]) (by simp [symSeg2CInit.res]))).trans hst5,
    htpc, hreg_pre.trans hreg5 (fun _ h => h) (fun _ h => h), ht13, ht14, ?_, hbuf5, hbits5, ?_,
    fun l hl => hdigs5 l (Nat.zero_le _) hl⟩
  · refine (hmem_top.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ha _ (by simp)
      · have h0 := ha (0x1a48, 0x1a70) (by simp); omega)).trans
      (hmem5.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1a48, 0x1a70) (by simp); omega))
  · rw [hmem5 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      · left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    rw [hmem4, hmem3 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hudig5

set_option maxHeartbeats 4000000 in
theorem route_params_ok (f : Fin 4) (j : Nat) (hj : j < 36) :
    let m := (routeMods f).getD j 1
    let b := (routeBits f).getD j 0
    let k := (routeDigitIndices f).getD j 0
    1 ≤ m ∧ m < 2048 ∧ b ≤ 55 ∧ k < 36 ∧ GoodArg m (56 - b) k := by
  revert j
  fin_cases f <;> decide +kernel

set_option maxHeartbeats 4000000 in
/-- Yukon R1: word `37 f + j` of `routeTab` is the `lui` operand of slot `j` of route `f`. -/
theorem routeTab_ok (f : Fin 4) (j : Nat) (hj : j < 36) :
    BitVec.ofNat 64 (routeTab.getD (37 * f.val + j) 0) =
      ((arg20 ((routeMods f).getD j 1) (56 - (routeBits f).getD j 0)
        (8 * (143 + (routeDigitIndices f).getD j 0))).zeroExtend 32 <<< 12).signExtend 64 := by
  revert j
  fin_cases f <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem routeTab_nz (f : Fin 4) (j : Nat) (hj : j < 36) :
    routeTab.getD (37 * f.val + j) 0 ≠ 0 ∧ routeTab.getD (37 * f.val + j) 0 < 2 ^ 64 := by
  revert j
  fin_cases f <;> decide +kernel

theorem routeTab_end (f : Fin 4) : routeTab.getD (37 * f.val + 36) 0 = 0 := by
  fin_cases f <;> rfl

abbrev slotClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29, .x31]

theorem callUnpack_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (cur j m wh k : Nat) (hgood : GoodArg m wh k) (hcur : K4 ≤ cur ∧ cur < K4 + 128)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [callAt cur IDX_UNPACK])
    (hj : j < 36) (hm1 : 1 ≤ m) (hm2 : m < 2048) (hwh1 : 1 ≤ wh) (hwh2 : wh ≤ 56) (hk : k < 36)
    (P N : Nat) (hPW : P + (64 + wh) ≤ 22032)
    (nd : Node) (hnd : InMerkle nd)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur))
    (hx10 : s.getReg .x10 = (((arg20 m wh (8 * (143 + k))).zeroExtend 32 <<< 12).signExtend 64))
    (hbuf : BitBuf s P N) (hnode : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64) :
    ∃ t steps cyc, steps ≤ 54 ∧ cyc ≤ 69 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (cur + 1)) ∧
      RegsPreserved slotClob s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) ∧
      t.getReg .x14 = 0x1a20#64 ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8)] s t ∧
      BitBuf t (P + (64 + wh)) (N + (nd.toNat / m % 2 ^ (64 + wh)) * 2 ^ P) := by
  have hcurK : K4 ≤ cur ∧ cur < K4 + 128 := hcur
  unfold K4 at hcurK
  have s1 := step_callAt (by unfold IDX_UNPACK; omega)
    (.inl (by unfold IDX_UNPACK; omega)) hc s hpc
  let u2 := (s.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_UNPACK))
  have hu2_10 : u2.getReg .x10 = s.getReg .x10 := rfl
  obtain ⟨u4,s2,hu4_pc,hu4_10,hu4_11,hu4_12,regs,mem⟩ :=
    unpack_run hlp.unpack u2 rfl m wh k (hu2_10.trans hx10) hgood
  have hmem_u4 : ∀ a, u4.getMem a = s.getMem a := fun a => mem a
  have hreg_u4 : RegsPreserved [.x10,.x11,.x12,.x31] s u4 := by
    intro r hr
    have hr31 : r ≠ .x31 := fun h => hr (by simp [h])
    rw [regs r (by simp at hr ⊢; tauto)]
    simp only [u2,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hr31.symm]
  have hu4_31 : u4.getReg .x31 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [regs .x31 (by decide)]; rfl
  obtain ⟨t, st_pp, cyc_pp, hst_pp_le, hcyc_pp_le, hst_pp, htpc, hreg_pp, ht13, htdig, hmem_pp, hbuf_pp⟩ :=
    pack_path_run hlp.packPath hlp.ppJump hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet u4 hu4_pc
      P N (hbuf.of_frame (rs := []) (hreg_u4 .x15 (by decide)) (hreg_u4 .x16 (by decide)) (hreg_u4 .x17 (by decide))
        (fun a _ => hmem_u4 a) (fun _ h => by cases h))
      j m wh k hj hm1 hm2 hwh1 hwh2 hk hPW nd hnd
      (hnode.of_memEqOutside (ranges := []) (fun a _ => hmem_u4 a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      hu4_10 hu4_11 hu4_12 (by rw [hreg_u4 .x13 (by decide), hx13]) (by rw [hreg_u4 .x14 (by decide), hx14])
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [htpc, hu4_31]
    exact bv_ret_base_align hc (by omega) (cur + 1) (by omega)
  refine ⟨t, 9 + st_pp, 9 + cyc_pp, by omega, by omega,
    (s1.trans s2).trans hst_pp,
    htpc', RegsPreserved.trans (c := slotClob) hreg_u4 hreg_pp (by decide) (by decide), ht13,
    by rw [hreg_pp .x14 (by decide), hreg_u4 .x14 (by decide), hx14],
    htdig, fun a ha => (hmem_pp a ha).trans (hmem_u4 a), hbuf_pp⟩

def streamPrefix (pos : HTPos) (nds : List Node) (n : Nat) : Nat :=
  ((List.range n).map fun j =>
    (nds.getD j 0).toNat / slotMod pos j % 2 ^ slotWidth pos j * 2 ^ slotOff pos j).sum

theorem slotOff_succ (pos : HTPos) (n : Nat) (hn : n < N_MERKLE) :
    slotOff pos (n + 1) = slotOff pos n + slotWidth pos n := by
  unfold slotOff slotWidth
  have hlen : (slotBits pos).length = N_MERKLE := (stream_route pos).1
  rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  congr 2
  rw [List.getD_eq_getElem _ _ (by omega)]

theorem streamPrefix_succ (pos : HTPos) (nds : List Node) (n : Nat) :
    streamPrefix pos nds (n + 1) =
      streamPrefix pos nds n +
        (nds.getD n 0).toNat / slotMod pos n % 2 ^ slotWidth pos n * 2 ^ slotOff pos n := by
  unfold streamPrefix
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem streamPrefix_lt (pos : HTPos) (nds : List Node) (n : Nat) (hn : n ≤ N_MERKLE) :
    streamPrefix pos nds n < 2 ^ slotOff pos n := by
  induction n with
  | zero => simp [streamPrefix, slotOff]
  | succ n ih =>
    rw [streamPrefix_succ, slotOff_succ pos n (by omega)]
    exact append_lt (ih (by omega)) (Nat.mod_lt _ (by positivity))

theorem streamPrefix_36 (pos : HTPos) (nds : List Node) :
    streamPrefix pos nds 36 = (streamOf pos nds).toNat := by
  unfold streamOf
  rw [BitVec.toNat_ofNat]
  have hlt := streamPrefix_lt pos nds 36 le_rfl
  rw [(stream_route pos).2] at hlt
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem nat_append_pow_eq (a b c e1 e2 : Nat) :
    a + b * 2 ^ e1 + c * 2 ^ (e1 + e2) = a + (b + c * 2 ^ e2) * 2 ^ e1 := by
  rw [pow_add, Nat.add_mul, Nat.add_assoc]
  congr 1; rw [Nat.mul_comm (2 ^ e1) (2 ^ e2), ← Nat.mul_assoc]

/-! Yukon R1: the slot loop at word 64. -/

shrincs_block symSeg3Head := symRun {} seg3_head 0x1000#64 6
private theorem indepSeg3Head : allPcIndep seg3_head = true := rfl
private theorem presSeg3Head : regFilePreserved [.x10, .x30] symSeg3Head.res.st.regs = true := rfl

theorem decode_seg3_back : decodeInstruction 0xff1ff06f#32 =
    some (.base (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 16)))) := rfl

theorem seg3_head_run {im : Image} {base : Word}
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 64))) seg3_head)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (K4 + 64))) (i : Nat) (hi : i < 148)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * i)) (hr : RouteTabAt s) :
    ∃ u, Steps im s 3 3 u ∧
      u.pc = (if routeTab.getD i 0 = 0 then base + BitVec.ofNat 64 (4 * (K4 + 69))
        else base + BitVec.ofNat 64 (4 * (K4 + 67))) ∧
      u.getReg .x10 = BitVec.ofNat 64 (routeTab.getD i 0) ∧
      u.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (i + 1)) ∧
      RegsPreserved [.x10, .x30] s u ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hobl : symSeg3Head.res.obligs s := by
    simp only [Result.obligs, symSeg3Head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx30,
      BitVec.add_zero]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hst := symRun_reloc symSeg3Head indepSeg3Head hc s hpc hobl
  set u := symSeg3Head.res.st.toState s
    (symSeg3Head.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * (K4 + 64))) - 0x1000#64)) with hu
  have hreg : RegsPreserved [.x10, .x30] s u := SymState.regsPreserved presSeg3Head s _
  have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hval := hr i hi
  have h10 : u.getReg .x10 = BitVec.ofNat 64 (routeTab.getD i 0) := by
    simp only [hu, SymState.toState_getReg, symSeg3Head.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, memEval, hx30, BitVec.add_zero]
    exact hval
  have h30 : u.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (i + 1)) := by
    simp only [hu, SymState.toState_getReg, symSeg3Head.res, RegFile.get, E.eval, BinOp.eval, hx30]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    congr 1
  refine ⟨u, Steps.of_eq hst (by simp [symSeg3Head.res]) (by simp [symSeg3Head.res]), ?_, h10, h30,
    hreg, hmem⟩
  have hlt : routeTab.getD i 0 < 2 ^ 64 := by
    have : ∀ i < 148, routeTab.getD i 0 < 2 ^ 64 := by decide +kernel
    exact this i hi
  by_cases hz : routeTab.getD i 0 = 0
  · rw [if_pos hz]
    simp only [hu, SymState.toState_pc, symSeg3Head.res, E.eval, CmpOp.eval, hx30, BitVec.add_zero,
      memEval, hval, hz, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 64))) _ _ (by decide)
  · rw [if_neg hz]
    have hne : (BitVec.ofNat 64 (routeTab.getD i 0) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply hz
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    simp only [hu, SymState.toState_pc, symSeg3Head.res, E.eval, CmpOp.eval, hx30, BitVec.add_zero,
      memEval, hval, hne, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 64))) _ _ (by decide)

set_option maxRecDepth 20000 in
theorem slotLoop_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (hcL : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 64))) seg3_loop)
    (f : Fin 4) (j : Nat) (hj : j < 36)
    (P N : Nat) (nd : Node) (hnd : InMerkle nd)
    (hPW : P + (64 + (56 - (routeBits f).getD j 0)) ≤ 22032)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (K4 + 64)))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (37 * f.val + j))) (hr : RouteTabAt s)
    (hbuf : BitBuf s P N) (hnode : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64) :
    let m := (routeMods f).getD j 1
    let wh := 56 - (routeBits f).getD j 0
    let k := (routeDigitIndices f).getD j 0
    ∃ t steps cyc, steps ≤ 58 ∧ cyc ≤ 73 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (K4 + 64)) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (37 * f.val + (j + 1))) ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) ∧
      t.getReg .x14 = 0x1a20#64 ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8)] s t ∧
      BitBuf t (P + (64 + wh)) (N + (nd.toNat / m % 2 ^ (64 + wh)) * 2 ^ P) := by
  intro m wh k
  obtain ⟨hm1, hm2, hb55, hk36, hgood⟩ := route_params_ok f j hj
  have hf4 := f.isLt
  obtain ⟨hcH, hcR⟩ := CodeAt.split (a := seg3_head) (b := [callAt (K4 + 67) IDX_UNPACK, 0xff1ff06f#32])
    hcL (len := 3) rfl
  obtain ⟨hcC, hcB⟩ := CodeAt.split (a := [callAt (K4 + 67) IDX_UNPACK]) (b := [0xff1ff06f#32]) hcR (len := 1) rfl
  change CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 67))) [callAt (K4 + 67) IDX_UNPACK] at hcC
  change CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 68))) [0xff1ff06f#32] at hcB
  obtain ⟨u, su, upc, u10, u30, ureg, umem⟩ :=
    seg3_head_run hcH s hpc (37 * f.val + j) (by omega) hx30 hr
  obtain ⟨hnz, _⟩ := routeTab_nz f j hj
  rw [if_neg hnz] at upc
  have hu10 := u10.trans (routeTab_ok f j hj)
  obtain ⟨v, st, cy, hst, hcy, sv, vpc, vreg, v13, v14, vdig, vmem, vbuf⟩ :=
    callUnpack_run hlp (K4 + 67) j m wh k hgood ⟨by omega, by omega⟩ hcC hj hm1 hm2 (by omega) (by omega)
      hk36 P N hPW nd hnd u upc hu10
      (hbuf.of_frame (rs := []) (ureg .x15 (by decide)) (ureg .x16 (by decide)) (ureg .x17 (by decide))
        (fun a _ => umem a) (fun _ h => by cases h))
      (hnode.of_memEqOutside (ranges := []) (fun a _ => umem a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      (by rw [ureg .x13 (by decide), hx13]) (by rw [ureg .x14 (by decide), hx14])
  have hfB : fetch im v = some (.base (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 16)))) := by
    rw [hcB.fetch v vpc, decode_seg3_back]
  have sb := Steps.of_j hfB
  have hback : v.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 16)) = base + BitVec.ofNat 64 (4 * (K4 + 64)) := by
    rw [vpc, signExtend21_ofNat_sub (by decide) (by decide), BitVec.add_assoc, bv_ofNat_add]
    congr 1
  rw [hback] at sb
  refine ⟨_, 3 + st + 1, 3 + cy + 1, by omega, by omega, (su.trans sv).trans sb, rfl,
    (RegsPreserved.trans (c := leafClob) ureg vreg (by decide) (by decide)).trans
      (setPC_regsPreserved leafClob v _) (fun _ h => h) (fun _ h => h),
    ?_, MachineState.getReg_setPC.trans v13, MachineState.getReg_setPC.trans v14,
    MachineState.getMem_setPC.trans vdig,
    fun a ha => MachineState.getMem_setPC.trans ((vmem a ha).trans (umem a)),
    vbuf.of_frame (rs := []) MachineState.getReg_setPC MachineState.getReg_setPC MachineState.getReg_setPC
      (fun _ _ => MachineState.getMem_setPC) (fun _ h => by cases h)⟩
  rw [MachineState.getReg_setPC]
  change v.getReg .x30 = _
  rw [vreg .x30 (by decide), u30]
  congr 2

theorem slotLoop_exit {im : Image} {base : Word}
    (hcL : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 64))) seg3_loop) (f : Fin 4)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (K4 + 64)))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (37 * f.val + 36))) (hr : RouteTabAt s) :
    ∃ u, Steps im s 3 3 u ∧ u.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4) ∧
      RegsPreserved [.x10, .x30] s u ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hf4 := f.isLt
  obtain ⟨u, su, upc, _, _, ureg, umem⟩ :=
    seg3_head_run (CodeAt.append_left (b := [callAt (K4 + 67) IDX_UNPACK, 0xff1ff06f#32]) hcL) s hpc (37 * f.val + 36) (by omega) hx30 hr
  rw [if_pos (routeTab_end f)] at upc
  exact ⟨u, su, upc, ureg, umem⟩

theorem routeSlots_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (pos : HTPos) (nds : List Node) (hnds : ∀ x ∈ nds, InMerkle x)
    (f : Fin 4) (hf : f.val = pos.flags)
    (hmods : slotMods pos = routeMods f) (hbits_eq : slotBits pos = routeBits f)
    (N0 : Nat) (_hN0 : N0 < 2 ^ OFF_STREAM) :
    ∀ (n : Nat) (_hn : n ≤ 36) (s : MachineState),
      CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 64))) seg3_loop →
      s.pc = base + BitVec.ofNat 64 (4 * (K4 + 64)) →
      s.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (37 * f.val)) →
      RouteTabAt s →
      s.getReg .x13 = BitVec.ofNat 64 (mnodeA 0) →
      s.getReg .x14 = 0x1a20#64 →
      BitBuf s OFF_STREAM N0 →
      (∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)) →
      ∃ t steps cyc, steps ≤ 58 * n ∧ cyc ≤ 73 * n ∧ Steps im s steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (K4 + 64)) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (37 * f.val + n)) ∧
        RouteTabAt t ∧
        t.getReg .x13 = BitVec.ofNat 64 (mnodeA n) ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1e98, 0x1fb8)] s t ∧
        BitBuf t (OFF_STREAM + slotOff pos n) (N0 + streamPrefix pos nds n * 2 ^ OFF_STREAM) ∧
        (∀ j < n, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))) =
          BitVec.ofNat 64 ((nds.getD j 0).toNat / slotMod pos j / 2 ^ slotWidth pos j)) := by
  intro n
  induction n with
  | zero =>
    intro _ s _ hpc hx30 hr hx13 hx14 hbuf _
    refine ⟨s, 0, 0, by omega, by omega, Steps.refl s, hpc,
      RegsPreserved.refl _ _, by simpa using hx30, hr, hx13, hx14, MemEqOutside.refl _ _,
      by simpa [slotOff, streamPrefix] using hbuf, fun j hj => by omega⟩
  | succ n ih =>
    intro hn s hc hpc hx30 hr hx13 hx14 hbuf hnodes
    have hwc := wire_consts
    obtain ⟨u, st1, cyc1, hst1_le, hcyc1_le, hst1, hupc, hreg1, hu30, hur, hu13, hu14, hmem1, hbuf1, hdigs1⟩ :=
      ih (by omega) s hc hpc hx30 hr hx13 hx14 hbuf hnodes
    obtain ⟨hm1, hm2, hb55, hk36, hgood⟩ := route_params_ok f n (by omega)
    have hm_eq : (routeMods f).getD n 1 = slotMod pos n := by unfold slotMod; rw [hmods]
    have hb_eq : (routeBits f).getD n 0 = (slotBits pos).getD n 0 := by rw [hbits_eq]
    have hk_eq : (routeDigitIndices f).getD n 0 = slotIndex pos n := by
      unfold slotIndex routeDigitIndices; rw [← hf]
    have hwh_eq : 64 + (56 - (routeBits f).getD n 0) = slotWidth pos n := by
      unfold slotWidth; rw [← hb_eq]; omega
    have hnd_in : InMerkle (nds.getD n 0) := by
      by_cases hlt : n < nds.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hnds _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (by omega)]; unfold InMerkle MERKLE_RADIX; decide
    have hnode_u : NodeAt u (BitVec.ofNat 64 (mnodeA n)) (nds.getD n 0) :=
      (hnodes n (by omega)).of_memEqOutside hmem1
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (mnodeA n) + 8#64).toNat = mnodeA n + 8 := by
            rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
          rcases hr with rfl | rfl <;> (right; rw [ha]; unfold mnodeA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (mnodeA n) + 16#64).toNat = mnodeA n + 16 := by
            rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
          rcases hr with rfl | rfl <;> (right; rw [ha]; unfold mnodeA; omega))
    have hPW : OFF_STREAM + slotOff pos n + (64 + (56 - (routeBits f).getD n 0)) ≤ 22032 := by
      rw [hwh_eq, Nat.add_assoc, ← slotOff_succ pos n (by omega)]
      have hle : slotOff pos (n + 1) ≤ slotOff pos N_MERKLE := by
        unfold slotOff
        have h1 : (slotBits pos).take N_MERKLE =
            (slotBits pos).take (n + 1) ++ ((slotBits pos).drop (n + 1)).take (N_MERKLE - (n + 1)) := by
          have := List.take_add (l := slotBits pos) (i := n + 1) (j := N_MERKLE - (n + 1))
          rw [show n + 1 + (N_MERKLE - (n + 1)) = N_MERKLE by omega] at this; exact this
        rw [h1, List.map_append, List.sum_append]; omega
      rw [(stream_route pos).2] at hle
      omega
    obtain ⟨t, st2, cyc2, hst2_le, hcyc2_le, hst2, htpc, hreg2, ht30, ht13, ht14, htdig, hmem2, hbuf2⟩ :=
      slotLoop_run hlp hc f n (by omega)
        (OFF_STREAM + slotOff pos n) (N0 + streamPrefix pos nds n * 2 ^ OFF_STREAM)
        (nds.getD n 0) hnd_in hPW u hupc hu30 hur hbuf1 hnode_u hu13 hu14
    rw [hwh_eq, hm_eq, hk_eq] at htdig
    rw [hwh_eq, hm_eq] at hbuf2
    have hP_eq : OFF_STREAM + slotOff pos n + slotWidth pos n = OFF_STREAM + slotOff pos (n + 1) := by
      rw [Nat.add_assoc, slotOff_succ pos n (by omega)]
    have hN_eq : N0 + streamPrefix pos nds n * 2 ^ OFF_STREAM +
        (nds.getD n 0).toNat / slotMod pos n % 2 ^ slotWidth pos n * 2 ^ (OFF_STREAM + slotOff pos n) =
        N0 + streamPrefix pos nds (n + 1) * 2 ^ OFF_STREAM := by
      rw [streamPrefix_succ]
      exact nat_append_pow_eq N0 (streamPrefix pos nds n)
        ((nds.getD n 0).toNat / slotMod pos n % 2 ^ slotWidth pos n) OFF_STREAM (slotOff pos n)
    rw [hP_eq, hN_eq] at hbuf2
    have hmem2' : MemEqOutside [(80, 80 + S_BYTES), (0x1e98, 0x1fb8)] u t :=
      hmem2.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1e98, 0x1fb8) (by simp); omega)
    have htr : RouteTabAt t := hur.frame hmem2' (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · left; decide
      · left; decide)
    refine ⟨t, st1 + st2, cyc1 + cyc2, by omega, by omega,
      hst1.trans hst2, htpc,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
      by rw [ht30], htr, ht13, ht14, hmem1.trans hmem2', hbuf2, ?_⟩
    intro j hj
    by_cases hjeq : j = n
    · subst hjeq; exact htdig
    · have hjlt : j < n := by omega
      have hne_idx : slotIndex pos j ≠ slotIndex pos n := by
        intro heq
        have hspec := (slot_order_spec pos.flags (slot_mod_spec pos).1).1
        have h1 := (hspec j (by omega)).2
        have h2 := (hspec n (by omega)).2
        unfold slotIndex at heq
        rw [heq] at h1; omega
      have hja : (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))).toNat =
          0x1a20 + 8 * (143 + slotIndex pos j) := by
        have h : slotIndex pos j < 36 := ((slot_order_spec pos.flags (slot_mod_spec pos).1).1 j (by omega)).1
        exact bv_ofNat_toNat_of_lt (by omega)
      change t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))) = _
      rw [hmem2 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · right; rw [hja]; omega
        · rw [hk_eq, hja]; omega)]
      exact hdigs1 j hjlt

shrincs_block symSeg3DispA := symRun {} seg3_dispA 0x1000#64 10
private theorem indepSeg3DispA : allPcIndep seg3_dispA = true := rfl
private theorem presSeg3DispA : regFilePreserved [.x5, .x6, .x7] symSeg3DispA.res.st.regs = true := rfl

shrincs_block symSeg3DispB := symRun {} seg3_dispB 0x1000#64 8
private theorem indepSeg3DispB : allPcIndep seg3_dispB = true := rfl
private theorem presSeg3DispB : regFilePreserved [.x5, .x6, .x7] symSeg3DispB.res.st.regs = true := rfl

shrincs_block symSeg3Setup := symRun {} seg3_setup 0x1000#64 6
private theorem indepSeg3Setup : allPcIndep seg3_setup = true := rfl
private theorem presSeg3Setup : regFilePreserved [.x5, .x30] symSeg3Setup.res.st.regs = true := rfl

theorem stage3_disp_run {im : Image} {base : Word}
    (hcP : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3)) seg3)
    (hcA : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_D1)) seg3dA)
    (hcB : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_D2)) seg3dB)
    (hcSet : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 60))) seg3_setup)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3))
    (gd : GoodDigest) (hdig : DigestInMem s gd) :
    ∃ t, Steps im s 16 19 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (K4 + 64)) ∧
      t.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (37 * gd.pos.flags)) ∧
      RegsPreserved [.x5, .x6, .x7, .x30] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- Yukon X9: the packer jumps to the dispatch's first piece (0x15ec)
  have hcP' : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3)) [jumpAt IDX_SEG3 IDX_D1] := hcP
  have hst00 := step_jumpAt (cur := IDX_SEG3) (tgt := IDX_D1) (by decide) (.inr ⟨by decide, by decide⟩) hcP' s hpc
  unfold seg3dA at hcA
  unfold seg3dB at hcB
  obtain ⟨hcA1, hcAJ⟩ := CodeAt.split hcA (len := 5) rfl
  obtain ⟨hcB1, hcBJ⟩ := CodeAt.split hcB (len := 4) rfl
  have hlf1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 gd.pos.lf1.val := by
    simpa [ADDR_POS, HTPos.leafAt] using hdig.leaf 1 (by decide)
  have hlf3 : s.getMem 0x1100#64 = BitVec.ofNat 64 gd.pos.lf3.val := by
    simpa [ADDR_POS, HTPos.leafAt] using hdig.leaf 3 (by decide)
  have hlf1' : (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1))).getMem 0x10f0#64 =
      BitVec.ofNat 64 gd.pos.lf1.val := MachineState.getMem_setPC.trans hlf1
  have hlf3' : (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1))).getMem 0x1100#64 =
      BitVec.ofNat 64 gd.pos.lf3.val := MachineState.getMem_setPC.trans hlf3
  have hsh1 : ((if (BitVec.ofNat 64 gd.pos.lf1.val).ult 960#64 then (1 : Word) else 0) ^^^ 1#64) =
      BitVec.ofNat 64 (shallow 1 gd.pos.lf1.val) := by
    have hlt : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have hdef : shallow 1 gd.pos.lf1.val = if 960 ≤ gd.pos.lf1.val then 1 else 0 := rfl
    rw [hdef, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : gd.pos.lf1.val < 2 ^ 64),
      show (960#64 : Word).toNat = 960 from rfl]
    by_cases h : 960 ≤ gd.pos.lf1.val
    · rw [if_pos h, decide_eq_false (by omega)]; rfl
    · rw [if_neg h, decide_eq_true (by omega)]; rfl
  have hsh3 : ((if (BitVec.ofNat 64 gd.pos.lf3.val).ult 312#64 then (1 : Word) else 0) ^^^ 1#64) =
      BitVec.ofNat 64 (shallow 3 gd.pos.lf3.val) := by
    have hlt : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    have hdef : shallow 3 gd.pos.lf3.val = if 312 ≤ gd.pos.lf3.val then 1 else 0 := rfl
    rw [hdef, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : gd.pos.lf3.val < 2 ^ 64),
      show (312#64 : Word).toNat = 312 from rfl]
    by_cases h : 312 ≤ gd.pos.lf3.val
    · rw [if_pos h, decide_eq_false (by omega)]; rfl
    · rw [if_neg h, decide_eq_true (by omega)]; rfl
  have hoblA : symSeg3DispA.res.obligs (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1))) := by
    simp [Result.obligs, symSeg3DispA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstA := symRun_reloc symSeg3DispA indepSeg3DispA hcA1 (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1))) rfl hoblA
  set uA := symSeg3DispA.res.st.toState (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1)))
    (symSeg3DispA.res.pc.eval (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1))) +
      ((base + BitVec.ofNat 64 (4 * IDX_D1)) - 0x1000#64)) with huA
  have hregA : RegsPreserved [.x5, .x6, .x7] (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1))) uA :=
    SymState.regsPreserved presSeg3DispA _ _
  have hmemA : ∀ a, uA.getMem a = (s.setPC (base + BitVec.ofNat 64 (4 * IDX_D1))).getMem a :=
    SymState.memEq_of_nil rfl _ _
  have huApc : uA.pc = base + BitVec.ofNat 64 (4 * (IDX_D1 + 5)) := by
    simp only [huA, SymState.toState_pc, symSeg3DispA.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_D1)) _ _ (by decide)
  have huA6 : uA.getReg .x6 = BitVec.ofNat 64 (shallow 1 gd.pos.lf1.val) := by
    simp only [huA, SymState.toState_getReg, symSeg3DispA.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, show (0x1000#64 + 0xf0#64 : Word) = 0x10f0#64 from rfl, hlf1', hsh1]
  have huA7 : uA.getReg .x7 = BitVec.ofNat 64 gd.pos.lf3.val := by
    simp only [huA, SymState.toState_getReg, symSeg3DispA.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, show (0x1000#64 + 0x100#64 : Word) = 0x1100#64 from rfl, hlf3']
  have hstJ1 := step_jumpAt (cur := IDX_D1 + 5) (tgt := IDX_D2) (by decide) (.inl (by decide)) hcAJ uA huApc
  have hstB := symRun_reloc symSeg3DispB indepSeg3DispB hcB1 (uA.setPC (base + BitVec.ofNat 64 (4 * IDX_D2))) rfl
    (by simp [Result.obligs, symSeg3DispB.res, Oblig.all])
  set uB := symSeg3DispB.res.st.toState (uA.setPC (base + BitVec.ofNat 64 (4 * IDX_D2)))
    (symSeg3DispB.res.pc.eval (uA.setPC (base + BitVec.ofNat 64 (4 * IDX_D2))) +
      ((base + BitVec.ofNat 64 (4 * IDX_D2)) - 0x1000#64)) with huB
  have hregB : RegsPreserved [.x5, .x6, .x7] (uA.setPC (base + BitVec.ofNat 64 (4 * IDX_D2))) uB :=
    SymState.regsPreserved presSeg3DispB _ _
  have hmemB : ∀ a, uB.getMem a = (uA.setPC (base + BitVec.ofNat 64 (4 * IDX_D2))).getMem a :=
    SymState.memEq_of_nil rfl _ _
  have huBpc : uB.pc = base + BitVec.ofNat 64 (4 * (IDX_D2 + 4)) := by
    simp only [huB, SymState.toState_pc, symSeg3DispB.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_D2)) _ _ (by decide)
  have hu6 : uB.getReg .x6 = BitVec.ofNat 64 gd.pos.flags := by
    simp only [huB, SymState.toState_getReg, symSeg3DispB.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, MachineState.getReg_setPC, huA6, huA7, hsh3, show (1#64 : Word).toNat % 64 = 1 from rfl]
    unfold HTPos.flags
    have h1 : shallow 1 gd.pos.lf1.val < 2 := by unfold shallow; split <;> decide
    have h3 : shallow 3 gd.pos.lf3.val < 2 := by unfold shallow; split <;> decide
    rw [bv_or_shift_eq_add h1 (by decide) (by omega : shallow 3 gd.pos.lf3.val * 2 ^ 1 < 2 ^ 64)]
    congr 1; omega
  have hfl : gd.pos.flags < 4 := (slot_mod_spec gd.pos).1
  have hstJ0 := step_jumpAt (cur := IDX_D2 + 4) (tgt := IDX_BLKHI) (by decide) (.inr ⟨by decide, by decide⟩)
    hcBJ uB huBpc
  have hstJ : Steps im uB 1 1 (uB.setPC (base + BitVec.ofNat 64 (4 * (K4 + 60)))) := by
    rw [show BitVec.ofNat 64 (4 * (K4 + 60)) = BitVec.ofNat 64 (4 * IDX_BLKHI) from by decide]
    exact hstJ0
  have hu'6 : (uB.setPC (base + BitVec.ofNat 64 (4 * (K4 + 60)))).getReg .x6 = BitVec.ofNat 64 gd.pos.flags :=
    MachineState.getReg_setPC.trans hu6
  have hst1 := symRun_reloc symSeg3Setup indepSeg3Setup hcSet (uB.setPC (base + BitVec.ofNat 64 (4 * (K4 + 60)))) rfl
    (by simp [Result.obligs, symSeg3Setup.res, Oblig.all])
  set v := symSeg3Setup.res.st.toState (uB.setPC (base + BitVec.ofNat 64 (4 * (K4 + 60))))
    (symSeg3Setup.res.pc.eval (uB.setPC (base + BitVec.ofNat 64 (4 * (K4 + 60)))) +
      ((base + BitVec.ofNat 64 (4 * (K4 + 60))) - 0x1000#64)) with hv
  have hreg1 : RegsPreserved [.x5, .x30] (uB.setPC (base + BitVec.ofNat 64 (4 * (K4 + 60)))) v :=
    SymState.regsPreserved presSeg3Setup _ _
  have hreg1' : RegsPreserved [.x5, .x30] uB v := fun r hr => (hreg1 r hr).trans MachineState.getReg_setPC
  have hreg0 : RegsPreserved [.x5, .x6, .x7] s uB := fun r hr =>
    (hregB r hr).trans (MachineState.getReg_setPC.trans ((hregA r hr).trans MachineState.getReg_setPC))
  have hmem1 : ∀ a, v.getMem a = (uB.setPC (base + BitVec.ofNat 64 (4 * (K4 + 60)))).getMem a :=
    SymState.memEq_of_nil rfl _ _
  have hvpc : v.pc = base + BitVec.ofNat 64 (4 * (K4 + 64)) := by
    simp only [hv, SymState.toState_pc, symSeg3Setup.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 60))) _ _ (by decide)
  have hv30 : v.getReg .x30 = BitVec.ofNat 64 (0xfdf000 + 8 * (37 * gd.pos.flags)) := by
    simp only [hv, SymState.toState_getReg, symSeg3Setup.res, RegFile.get, E.eval, BinOp.eval, hu'6]
    rcases (show gd.pos.flags = 0 ∨ gd.pos.flags = 1 ∨ gd.pos.flags = 2 ∨ gd.pos.flags = 3 by omega) with
      hf | hf | hf | hf <;> rw [hf] <;> decide
  refine ⟨v,
    Steps.of_eq (((((hst00.trans hstA).trans hstJ1).trans hstB).trans hstJ).trans hst1)
      (by simp [symSeg3DispA.res, symSeg3DispB.res, symSeg3Setup.res])
      (by simp [symSeg3DispA.res, symSeg3DispB.res, symSeg3Setup.res]),
    hvpc, hv30, (RegsPreserved.trans (c := [.x5, .x6, .x7, .x30]) hreg0 hreg1' (by decide) (by decide)),
    fun a => (hmem1 a).trans (MachineState.getMem_setPC.trans ((hmemB a).trans
      (MachineState.getMem_setPC.trans ((hmemA a).trans MachineState.getMem_setPC))))⟩

theorem stage3_run {im : Image} {base : Word}
    (hc3 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3)) seg3)
    (hcA : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_D1)) seg3dA)
    (hcB : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_D2)) seg3dB)
    (hc3b : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 60))) seg3b) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3))
    (p : ParsedSig) (nds : List Node) (gd : GoodDigest)
    (hnds : ∀ x ∈ nds, InMerkle x) (hpf : PackFields p gd nds)
    (hdig : DigestInMem s gd) (hroute : RouteTabAt s)
    (hnodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0))
    (hx13 : s.getReg .x13 = 0x30a0#64) (hx14 : s.getReg .x14 = 0x1a20#64)
    (N : Nat) (hbuf : BitBuf s OFF_STREAM N)
    (hbits : ∀ k < OFF_STREAM, N.testBit k = (encodeSig p).getLsbD k) :
    ∃ t steps cyc N', steps ≤ 2150 ∧ cyc ≤ 2700 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1e98, 0x1fb8)] s t ∧
      BitBuf t OFF_SMALL N' ∧
      (∀ k < OFF_SMALL, N'.testBit k = (encodeSig p).getLsbD k) ∧
      (∀ k < 36, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (if h : k < N_MERKLE then p.hi ⟨k, h⟩ else 0)) := by
  have hwc := wire_consts
  unfold seg3b at hc3b
  obtain ⟨hcSet, hcL⟩ := CodeAt.split hc3b (len := 4) rfl
  obtain ⟨u, hst0, hupc, hu30, hreg0, hmem0⟩ := stage3_disp_run hc3 hcA hcB hcSet s hpc gd hdig
  set f : Fin 4 := ⟨gd.pos.flags, (slot_mod_spec gd.pos).1⟩
  have hrl := route_layout gd.pos
  have hru : RouteTabAt u := hroute.keep fun a _ _ => hmem0 a
  obtain ⟨v, st1, cyc1, hst1_le, hcyc1_le, hst1, hvpc, hreg1, hv30, hvr, _, hv14, hmem1, hbuf1, hdigs1⟩ :=
    routeSlots_run hlp gd.pos nds hnds f rfl hrl.1 hrl.2 N hbuf.lt 36 le_rfl u
      hcL hupc hu30 hru (by rw [hreg0 .x13 (by decide), hx13]; rfl)
      (by rw [hreg0 .x14 (by decide), hx14])
      (hbuf.of_frame (rs := []) (hreg0 .x15 (by decide)) (hreg0 .x16 (by decide)) (hreg0 .x17 (by decide))
        (fun a _ => hmem0 a) (fun _ h => by cases h))
      (fun j hj => (hnodes j hj).of_memEqOutside (ranges := []) (fun a _ => hmem0 a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
  obtain ⟨w, hstE, hwpc, hregE, hmemE⟩ := slotLoop_exit hcL f v hvpc hv30 hvr
  have hbuf_eq : OFF_STREAM + slotOff gd.pos 36 = OFF_SMALL := by
    rw [(stream_route gd.pos).2]
  have hN_eq : N + streamPrefix gd.pos nds 36 * 2 ^ OFF_STREAM =
      N + p.stream.toNat * 2 ^ OFF_STREAM := by
    rw [streamPrefix_36, hpf.2]
  rw [hbuf_eq, hN_eq] at hbuf1
  have hbits_v : ∀ k < OFF_SMALL, (N + p.stream.toNat * 2 ^ OFF_STREAM).testBit k = (encodeSig p).getLsbD k := by
    intro k hk
    rw [testBit_append hbuf.lt]
    by_cases hk1 : k < OFF_STREAM
    · rw [if_pos hk1]; exact hbits k hk1
    · rw [if_neg hk1]
      unfold encodeSig
      rw [ofBits_getLsbD _ _ _ (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hk1, if_pos hk, BitVec.getLsbD]
  have hdigs_v : ∀ k < 36, w.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
      BitVec.ofNat 64 (if h : k < N_MERKLE then p.hi ⟨k, h⟩ else 0) := by
    intro k hk
    rw [hmemE, dif_pos hk, hpf.1 ⟨k, hk⟩]
    unfold highOf
    have hsb := (slot_order_spec gd.pos.flags (slot_mod_spec gd.pos).1).2 k hk
    have hsi : slotIndex gd.pos (slotBack gd.pos k) = k := hsb.2
    have hd := hdigs1 (slotBack gd.pos k) hsb.1
    rwa [hsi] at hd
  refine ⟨w, 16 + st1 + 3, 19 + cyc1 + 3, N + p.stream.toNat * 2 ^ OFF_STREAM,
    by omega, by omega, (hst0.trans hst1).trans hstE, hwpc,
    (RegsPreserved.trans (c := leafClob) hreg0 hreg1 (by decide) (fun _ h => h)).trans hregE
      (fun _ h => h) (by decide),
    by rw [hregE .x14 (by decide), hv14],
    fun a ha => (hmemE a).trans ((hmem1 a ha).trans (hmem0 a)),
    hbuf1.of_frame (rs := []) (hregE .x15 (by decide)) (hregE .x16 (by decide)) (hregE .x17 (by decide))
      (fun a _ => hmemE a) (fun _ h => by cases h), hbits_v, hdigs_v⟩

def AllSmallDigsAt (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ k < 179, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * k)) =
    BitVec.ofNat 64 ((smallDigits p).getD k 0)

theorem smallDigits_len (p : ParsedSig) : (smallDigits p).length = 179 := by
  simp [smallDigits, N_CHAINS, N_MERKLE]

theorem smallRad_pos : ∀ r ∈ smallRad, 0 < r := by decide
theorem smallRad_lt2048 : ∀ r ∈ smallRad, r < 2048 := by decide
theorem h0_prod_lt : (smallRad.take 7).prod < 2 ^ 30 := by decide

theorem valid_drop {rs xs : List Nat} (h : FracCodec.valid rs xs = true) (st : Nat) :
    FracCodec.valid (rs.drop st) (xs.drop st) = true := by
  induction st generalizing rs xs with
  | zero => simpa using h
  | succ st ih =>
    cases rs with
    | nil => cases xs with
      | nil => rfl
      | cons _ _ => simp [FracCodec.valid] at h
    | cons r rs => cases xs with
      | nil => simp [FracCodec.valid] at h
      | cons x xs => exact ih (FracCodec.valid_cons.mp h).2

theorem valid_take {rs xs : List Nat} (h : FracCodec.valid rs xs = true) (m : Nat) :
    FracCodec.valid (rs.take m) (xs.take m) = true := by
  induction m generalizing rs xs with
  | zero => rfl
  | succ m ih =>
    cases rs with
    | nil => cases xs with
      | nil => rfl
      | cons _ _ => simp [FracCodec.valid] at h
    | cons r rs => cases xs with
      | nil => simp [FracCodec.valid] at h
      | cons x xs =>
        obtain ⟨hx, hv⟩ := FracCodec.valid_cons.mp h
        exact FracCodec.valid_cons.mpr ⟨hx, ih hv⟩

theorem smallRad_drop_prod_le (st : Nat) : (smallRad.drop st).prod ≤ smallRad.prod := by
  have h1 : smallRad = smallRad.take st ++ smallRad.drop st := (List.take_append_drop st smallRad).symm
  have hpos : 0 < (smallRad.take st).prod :=
    FracCodec.prod_pos (fun r hr => smallRad_pos r (List.mem_of_mem_take hr))
  calc (smallRad.drop st).prod
      = 1 * (smallRad.drop st).prod := (Nat.one_mul _).symm
    _ ≤ (smallRad.take st).prod * (smallRad.drop st).prod := Nat.mul_le_mul_right _ hpos
    _ = (smallRad.take st ++ smallRad.drop st).prod := List.prod_append.symm
    _ = smallRad.prod := by rw [← h1]

theorem smallDigits_valid {p : ParsedSig} (henc : Encodable p) :
    FracCodec.valid smallRad (smallDigits p) = true := by
  rw [FracCodec.valid_iff_getD]
  refine ⟨by rw [smallDigits_len, smallRad_length], fun k hk => ?_⟩
  rw [smallDigits_len] at hk
  by_cases h11 : k < 11
  · have hsd : (smallDigits p).getD k 0 =
        ([p.nonce 0, p.nonce 1, p.nonce 2, p.nonce 3, p.nonce 4, p.authTopRem / 2 ^ 80,
          p.auth0Rem 0 / 2 ^ AUTH0_LO, p.auth0Rem 1 / 2 ^ AUTH0_LO,
          p.auth0Rem 2 / 2 ^ AUTH0_LO, p.auth0Rem 3 / 2 ^ AUTH0_LO, p.guard.toNat / 2 ^ 121]).getD k 0 := by
      unfold smallDigits
      rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
        List.getElem_append_left (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    have hsr : smallRad.getD k 0 =
        ([mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
          htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, HI_1]).getD k 0 := by
      unfold smallRad
      rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [N_CHAINS, pathRad]; omega),
        List.getElem_append_left (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    rw [hsd, hsr]
    interval_cases k
    · exact henc.2.1 0
    · exact henc.2.1 1
    · exact henc.2.1 2
    · exact henc.2.1 3
    · exact henc.2.1 4
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.1)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 0)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 1)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 2)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 3)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.2.1)
  · by_cases h143 : k < 143
    · set i := k - 11
      have hi : i < N_CHAINS := by change k - 11 < 132; omega
      have hsd : (smallDigits p).getD k 0 = (p.chainLike (1 + i)).toNat / 2 ^ 121 := by
        unfold smallDigits
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
          List.getElem_append_left (by simp [N_CHAINS]; omega),
          List.getElem_append_right (by simp; omega)]
        simp [i, hi]
      have hsr : smallRad.getD k 0 = HI_A := by
        unfold smallRad
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, pathRad]; omega),
          List.getElem_append_left (by simp [N_CHAINS]; omega),
          List.getElem_append_right (by simp; omega)]
        simp [List.getElem_replicate]
      rw [hsd, hsr]
      have hcl : p.chainLike (1 + i) = p.chains ⟨i, hi⟩ := by
        unfold ParsedSig.chainLike
        simp [hi]
      rw [hcl]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.2.2.1 ⟨i, hi⟩)
    · set j := k - 143
      have hj : j < N_MERKLE := by change k - 143 < 36; omega
      have hsd : (smallDigits p).getD k 0 = p.hi ⟨j, hj⟩ := by
        unfold smallDigits
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
          List.getElem_append_right (by simp [N_CHAINS]; omega)]
        simp [j, N_CHAINS]
      have hsr : smallRad.getD k 0 = pathRad.getD j 0 := by
        unfold smallRad
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, pathRad]; omega),
          List.getElem_append_right (by simp [N_CHAINS]; omega),
          List.getD_eq_getElem _ _ (by simp [pathRad]; change k - 143 < 36; omega)]
        simp [j, N_CHAINS]
      rw [hsd, hsr]
      exact henc.2.2.2.2.2.2.1 ⟨j, hj⟩

theorem encode_drop_lt {p : ParsedSig} (henc : Encodable p) (st : Nat) :
    FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) < 2 ^ SMALL_BITS := by
  have h1 : FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) < (smallRad.drop st).prod :=
    FracCodec.encode_lt (valid_drop (smallDigits_valid henc) st)
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 (smallRad_drop_prod_le st)) smallRad_prod

private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : (2 : Nat) ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

private theorem pow_small_lt_1216 : (2 : Nat) ^ SMALL_BITS < 2 ^ 1216 :=
  two_pow_lt_two_pow (by decide)

theorem encode_drop_split (p : ParsedSig) (st m : Nat) (_h : st + m ≤ 179) :
    FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) =
      FracCodec.encode (smallRad.drop (st + m)) ((smallDigits p).drop (st + m)) *
        ((smallRad.drop st).take m).prod +
      FracCodec.encode ((smallRad.drop st).take m) (((smallDigits p).drop st).take m) := by
  have hr : smallRad.drop st = (smallRad.drop st).take m ++ smallRad.drop (st + m) := by
    conv_lhs => rw [← List.take_append_drop m (smallRad.drop st)]
    rw [List.drop_drop, Nat.add_comm]
  have hd : (smallDigits p).drop st = ((smallDigits p).drop st).take m ++ (smallDigits p).drop (st + m) := by
    conv_lhs => rw [← List.take_append_drop m ((smallDigits p).drop st)]
    rw [List.drop_drop, Nat.add_comm]
  have hlen : (((smallDigits p).drop st).take m).length = ((smallRad.drop st).take m).length := by
    simp [List.length_take, List.length_drop, smallDigits_len, smallRad_length]
  conv_lhs => rw [hr, hd]
  rw [FracCodec.encode_append _ _ hlen, Nat.add_comm, Nat.mul_comm]

shrincs_block symSeg4ZeroPre := symRun {} seg4_zero_pre 0x1000#64 8
private theorem indepSeg4ZeroPre : allPcIndep seg4_zero_pre = true := rfl
private theorem presSeg4ZeroPre : regFilePreserved [.x5, .x6] symSeg4ZeroPre.res.st.regs = true := rfl

theorem stage4_zero_run {im : Image} {base : Word}
    (hcZ : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4)) seg4_zero)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4)) :
    ∃ t, Steps im s 118 118 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (K4 + 76)) ∧
      RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t (List.replicate 38 0) := by
  unfold seg4_zero at hcZ
  obtain ⟨hcPre, hcLoop⟩ := CodeAt.split hcZ (len := 4) rfl
  have hst1 := symRun_reloc symSeg4ZeroPre indepSeg4ZeroPre hcPre s hpc
    (by simp [Result.obligs, symSeg4ZeroPre.res, Oblig.all])
  set u := symSeg4ZeroPre.res.st.toState s
    (symSeg4ZeroPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG4)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x6] s u := SymState.regsPreserved presSeg4ZeroPre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * (IDX_SEG4 + 4)) := by
    simp only [hu, SymState.toState_pc, symSeg4ZeroPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG4)) _ _ (by decide)
  obtain ⟨t, hst2, htpc, hreg2, hzero, hmem2⟩ :=
    zeroLoop_spec hcLoop 0x1800 0x1930 (by decide) (by decide) (by decide) (by decide)
      37 0x1800 (by decide) le_rfl (by decide) u hupc
      (by simp [hu, symSeg4ZeroPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symSeg4ZeroPre.res, RegFile.get, E.eval, BinOp.eval])
  refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [symSeg4ZeroPre.res]) (by simp [symSeg4ZeroPre.res]),
    by rw [htpc, BitVec.add_assoc, bv_ofNat_add]; rfl,
    hreg1.trans hreg2 (fun _ h => h) (by decide),
    fun a ha => (hmem2 a ha).trans (hmem1 a),
    ⟨by decide, fun x hx => by simp only [List.mem_replicate] at hx; rw [hx.2]; decide, fun i hi => ?_⟩⟩
  have hget : (List.replicate 38 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  rw [hget]
  exact hzero (0x1800 + 8 * i) (by omega) (by omega) (by omega)

theorem hornerSteps_run {im : Image} {base : Word} :
    ∀ (rs ds : List Nat) (st cur acc : Nat),
      ds.length = rs.length →
      (∀ r ∈ rs, r < 2048) →
      8 * (st + rs.length) < 2048 →
      CodeAt im (base + BitVec.ofNat 64 (4 * cur)) (hornerSteps st rs) →
      ∀ (s : MachineState),
        s.pc = base + BitVec.ofNat 64 (4 * cur) →
        s.getReg .x11 = BitVec.ofNat 64 acc →
        s.getReg .x14 = 0x1a20#64 →
        (∀ j < rs.length, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (st + j))) =
          BitVec.ofNat 64 (ds.getD j 0)) →
      ∃ t, Steps im s (4 * rs.length) (7 * rs.length) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (cur + 4 * rs.length)) ∧
        RegsPreserved [.x5, .x11] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 (FracCodec.encode rs ds + rs.prod * acc) ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rs
  induction rs with
  | nil =>
    intro ds st cur acc hlen _ _ _ s hpc hx11 _ _
    cases ds with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨s, Steps.refl _, by simpa using hpc, RegsPreserved.refl _ _, by simpa using hx11, fun _ => rfl⟩
  | cons r rs' ih =>
    intro ds st cur acc hlen hrs hst hc s hpc hx11 hx14 hdigs
    cases ds with
    | nil => simp at hlen
    | cons d ds' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold hornerSteps at hc
      obtain ⟨hcPre, hcTail⟩ := CodeAt.split hc (len := 4 * rs'.length) (hornerSteps_len (st + 1) rs')
      obtain ⟨u, hst0, hupc, hreg0, hu11, hmem0⟩ :=
        ih ds' (st + 1) cur acc hlen
          (fun x hx => hrs x (by simp [hx]))
          (by simp only [List.length_cons] at hst; omega)
          hcPre s hpc hx11 hx14
          (fun j hj => by
            have := hdigs (j + 1) (by simp only [List.length_cons]; omega)
            rw [show st + (j + 1) = (st + 1) + j by omega] at this
            simpa using this)
      have hc0 : CodeAt im (base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length)))
          [encADDI 5#5 0#5 (BitVec.ofNat 12 r)] :=
        CodeAt.append_left (b := [W_MUL_11_5, encLD 5#5 14#5 (BitVec.ofNat 12 (8 * st)), W_ADD_11_5]) hcTail
      obtain ⟨_, hcTail1⟩ := CodeAt.split hcTail (len := 1) (a := [encADDI 5#5 0#5 (BitVec.ofNat 12 r)]) rfl
      obtain ⟨hc1, hcTail2⟩ := CodeAt.split hcTail1 (len := 1) (a := [W_MUL_11_5]) rfl
      obtain ⟨hc2, hc3⟩ := CodeAt.split hcTail2 (len := 1) (a := [encLD 5#5 14#5 (BitVec.ofNat 12 (8 * st))]) rfl
      have hr_lt : r < 2048 := hrs r (by simp)
      have hst_lt : 8 * st < 2048 := by simp only [List.length_cons] at hst; omega
      have hst1 := step_addi hc0 u hupc
      set u1 := (u.setReg .x5 (u.getReg .x0 + signExtend12 (BitVec.ofNat 12 r))).setPC
        (base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length)) + 4#64) with hu1
      have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length + 1)) := by
        rw [hu1]; exact pc_add4 base _
      have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 r := by
        rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
          show u.getReg .x0 = 0#64 from rfl, BitVec.zero_add, signExtend12_ofNat_lt hr_lt]
      have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (FracCodec.encode rs' ds' + rs'.prod * acc) := by
        rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu11]
      have hu1_14 : u1.getReg .x14 = 0x1a20#64 := by
        rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hreg0 .x14 (by decide), hx14]
      have hst2 := step_mul_11_5 hc1 u1 hu1pc
      set u2 := (u1.setReg .x11 (u1.getReg .x11 * u1.getReg .x5)).setPC
        (base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length + 1)) + 4#64) with hu2
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length + 1 + 1)) := by
        rw [hu2]; exact pc_add4 base _
      have hu2_14 : u2.getReg .x14 = 0x1a20#64 := by
        rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_14]
      have haddr : u2.getReg .x14 + signExtend12 (BitVec.ofNat 12 (8 * st)) =
          BitVec.ofNat 64 (0x1a20 + 8 * st) := by
        rw [hu2_14, signExtend12_ofNat_lt hst_lt, show (0x1a20#64 : Word) = BitVec.ofNat 64 0x1a20 from rfl,
          bv_ofNat_add]
      have haddr_toNat : (BitVec.ofNat 64 (0x1a20 + 8 * st)).toNat = 0x1a20 + 8 * st :=
        bv_ofNat_toNat_of_lt (by omega)
      have hvld : accessValid (u2.getReg .x14 + signExtend12 (BitVec.ofNat 12 (8 * st))) 8 = true := by
        rw [haddr]
        exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega)
          (by rw [haddr_toNat]; omega)
      have hst3 := step_ld hc2 u2 hu2pc hvld
      set u3 := (u2.setReg .x5 (u2.getMem (u2.getReg .x14 + signExtend12 (BitVec.ofNat 12 (8 * st))))).setPC
        (base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length + 1 + 1)) + 4#64) with hu3
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length + 1 + 1 + 1)) := by
        rw [hu3]; exact pc_add4 base _
      have hst4 := step_add_11_5 hc3 u3 hu3pc
      set u4 := (u3.setReg .x11 (u3.getReg .x11 + u3.getReg .x5)).setPC
        (base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length + 1 + 1 + 1)) + 4#64) with hu4
      have hreg_step : RegsPreserved [.x5, .x11] u u4 := by
        have r1 : RegsPreserved [.x5, .x11] u u1 :=
          (setReg_regsPreserved (clob := [.x5, .x11]) (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
        have r2 : RegsPreserved [.x5, .x11] u1 u2 :=
          (setReg_regsPreserved (clob := [.x5, .x11]) (by decide) u1 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
        have r3 : RegsPreserved [.x5, .x11] u2 u3 :=
          (setReg_regsPreserved (clob := [.x5, .x11]) (by decide) u2 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
        have r4 : RegsPreserved [.x5, .x11] u3 u4 :=
          (setReg_regsPreserved (clob := [.x5, .x11]) (by decide) u3 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
        exact ((r1.trans r2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)).trans
          r4 (fun _ h => h) (fun _ h => h)
      have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (FracCodec.encode (r :: rs') (d :: ds') + (r :: rs').prod * acc) := by
        have hd0 : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st)) = BitVec.ofNat 64 d := by
          simpa using hdigs 0 (by simp)
        have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 ((FracCodec.encode rs' ds' + rs'.prod * acc) * r) := by
          rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1_11, hu1_5,
            ← BitVec.ofNat_mul]
        have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 ((FracCodec.encode rs' ds' + rs'.prod * acc) * r) := by
          rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_11]
        have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 d := by
          rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
            hu2, MachineState.getMem_setPC, MachineState.getMem_setReg,
            hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0, hd0]
        rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3_11, hu3_5,
          ← BitVec.ofNat_add]
        simp only [FracCodec.encode_cons, List.prod_cons]
        apply congrArg (BitVec.ofNat 64); ring
      refine ⟨u4,
        Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4)
          (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega),
        by rw [hu4]; change base + BitVec.ofNat 64 (4 * (cur + 4 * rs'.length + 1 + 1 + 1)) + 4#64 = _
           rw [pc_add4, show cur + 4 * rs'.length + 1 + 1 + 1 + 1 = cur + 4 * (r :: rs').length by simp only [List.length_cons]; omega],
        hreg0.trans hreg_step (fun _ h => h) (fun _ h => h),
        hu4_11,
        fun a => by rw [hu4, hu3, hu2, hu1]; simp [hmem0 a]⟩

theorem hornerGroup_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (st cur : Nat) (rs ds : List Nat) (hne : rs ≠ []) (hlen : ds.length = rs.length)
    (hval : FracCodec.valid rs ds = true)
    (hrs : ∀ r ∈ rs, r < 2048) (hprod : rs.prod < 2 ^ 30)
    (hst : 8 * (st + rs.length) < 2048)
    (hcur_lt : K4 ≤ cur ∧ cur + 4 * rs.length < K4 + 1024)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) (hornerGroupCode st cur rs))
    (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur))
    (hls : Limbs38At s ls)
    (hfit : FracCodec.ofLimbs ls * rs.prod + FracCodec.encode rs ds < 2 ^ 1216)
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hdigs : ∀ j < rs.length, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (st + j))) =
      BitVec.ofNat 64 (ds.getD j 0)) :
    ∃ t ls', Steps im s (4 * rs.length + 348) (7 * rs.length + 459) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (cur + 4 * rs.length)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31] s t ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * rs.prod + FracCodec.encode rs ds := by
  have hpos : 1 ≤ rs.length := List.length_pos_iff.mpr hne
  have hdne : ds ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  unfold hornerGroupCode at hc
  set L := rs.length
  set mulIdx := cur + 1 + 4 * rs.dropLast.length + 2
  have hmulIdx : mulIdx = cur + 4 * L - 1 := by simp only [mulIdx, List.length_dropLast]; omega
  obtain ⟨h3, hcCall⟩ := CodeAt.split hc (len := 1 + 4 * rs.dropLast.length + 2) (by
    simp [encLI31, hornerSteps_len]; omega)
  obtain ⟨h2, hcLi⟩ := CodeAt.split h3 (len := 1 + 4 * rs.dropLast.length) (by
    simp [hornerSteps_len]; omega)
  obtain ⟨hcInit, hcBody⟩ := CodeAt.split h2 (len := 1) rfl
  have hlast_off : 8 * (st + L - 1) < 2048 := by omega
  have haddr : s.getReg .x14 + signExtend12 (BitVec.ofNat 12 (8 * (st + L - 1))) =
      BitVec.ofNat 64 (0x1a20 + 8 * (st + L - 1)) := by
    rw [hx14, signExtend12_ofNat_lt hlast_off, show (0x1a20#64 : Word) = BitVec.ofNat 64 0x1a20 from rfl,
      bv_ofNat_add]
  have haddr_toNat : (BitVec.ofNat 64 (0x1a20 + 8 * (st + L - 1))).toNat = 0x1a20 + 8 * (st + L - 1) :=
    bv_ofNat_toNat_of_lt (by omega)
  have hst1 := step_ld hcInit s hpc (by
    change accessValid (s.getReg .x14 + signExtend12 (BitVec.ofNat 12 (8 * (st + L - 1)))) 8 = true
    rw [haddr]
    exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega)
      (by rw [haddr_toNat]; omega))
  set u1 := (s.setReg .x11 (s.getMem (s.getReg .x14 + signExtend12 (BitVec.ofNat 12 (8 * (st + L - 1)))))).setPC
    (base + BitVec.ofNat 64 (4 * cur) + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [hu1]; exact pc_add4 base cur
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 (ds.getLast hdne) := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    have hlast := hdigs (L - 1) (by omega)
    rw [show st + (L - 1) = st + L - 1 by omega] at hlast
    rw [hlast, List.getD_eq_getElem _ _ (by omega), List.getLast_eq_getElem]
    apply congrArg (BitVec.ofNat 64); congr 1; omega
  have hu1_14 : u1.getReg .x14 = 0x1a20#64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx14]
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31] s u1 :=
    (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31]) (by decide) s _).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  obtain ⟨u2, hst2, hu2pc, hreg2, hu2_11, hmem2⟩ :=
    hornerSteps_run rs.dropLast ds.dropLast st (cur + 1) (ds.getLast hdne)
      (by simp [hlen, L])
      (fun r hr => hrs r (List.dropLast_subset rs hr))
      (by simp only [List.length_dropLast]; omega)
      hcBody u1 hu1pc hu1_11 hu1_14
      (fun j hj => by
        rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
        have hj' : j < L := by simp only [List.length_dropLast] at hj; omega
        rw [hdigs j hj']
        apply congrArg (BitVec.ofNat 64)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp [hlen]; omega),
          List.getElem_dropLast])
  have henc_eq : FracCodec.encode rs.dropLast ds.dropLast + rs.dropLast.prod * ds.getLast hdne =
      FracCodec.encode rs ds := by
    have hr_sp : rs = rs.dropLast ++ [rs.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hd_sp : ds = ds.dropLast ++ [ds.getLast hdne] := (List.dropLast_append_getLast hdne).symm
    conv_rhs => rw [hr_sp, hd_sp]
    rw [FracCodec.encode_append _ _ (by simp [hlen, L])]
    simp [FracCodec.encode]
  rw [henc_eq] at hu2_11
  have hst3 := step_li31 (rd := 10#5) (by decide) hprod hcLi u2 (by
    rw [hu2pc, show cur + 1 + 4 * rs.dropLast.length = cur + (1 + 4 * rs.dropLast.length) by omega])
  set u3 := (u2.setReg .x10 (BitVec.ofNat 64 rs.prod)).setPC
    (base + BitVec.ofNat 64 (4 * (cur + (1 + 4 * rs.dropLast.length))) + 8#64) with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * mulIdx) := by
    rw [hu3]; change base + BitVec.ofNat 64 (4 * (cur + (1 + 4 * rs.dropLast.length))) + 8#64 = _
    rw [show (8#64 : Word) = BitVec.ofNat 64 (4 * 2) from rfl, pc_add_off,
      show cur + (1 + 4 * rs.dropLast.length) + 2 = mulIdx by simp only [mulIdx]; omega]
  have hreg3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31] u2 u3 :=
    (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31]) (by decide) u2 _).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hcCall' : CodeAt im (base + BitVec.ofNat 64 (4 * mulIdx)) [callAt mulIdx IDX_MULABS] :=
    CodeAt.of_eq_pc hcCall (by rw [show cur + (1 + 4 * rs.dropLast.length + 2) = mulIdx by simp only [mulIdx]; omega])
  have hmb : K4 ≤ cur ∧ cur + 4 * L < K4 + 1024 := hcur_lt
  unfold K4 at hmb
  have hst40 := step_callAt (cur := mulIdx) (tgt := IDX_MULABS) (by unfold IDX_MULABS; omega)
    (.inl (by unfold IDX_MULABS; omega)) hcCall' u3 hu3pc
  have hst4 : Steps im u3 1 1 ((u3.setReg .x31 (base + BitVec.ofNat 64 (4 * (mulIdx + 1)))).setPC
      (base - BitVec.ofNat 64 (4 * 4611686018427386630))) := by
    rw [BitVec.sub_eq_add_neg,
      show (-(BitVec.ofNat 64 (4 * 4611686018427386630)) : Word) = BitVec.ofNat 64 (4 * IDX_MULABS) from by decide]
    exact hst40
  set u4 := (u3.setReg .x31 (base + BitVec.ofNat 64 (4 * (mulIdx + 1)))).setPC
    (base - BitVec.ofNat 64 (4 * 4611686018427386630)) with hu4
  have hreg4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31] u3 u4 :=
    (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31]) (by decide) u3 _).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hmem_u4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
    rw [hu4, hu3, MachineState.getMem_setPC, MachineState.getMem_setReg,
      MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2 a,
      hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hls4 : Limbs38At u4 ls := ⟨hls.1, hls.2.1, fun i hi => by rw [hmem_u4]; exact hls.2.2 i hi⟩
  have henc_lt : FracCodec.encode rs ds < 2 ^ 32 := lt_trans (FracCodec.encode_lt hval) (by omega)
  obtain ⟨t, ls', hst5, htpc, hreg5, hmem5, hls', hof'⟩ :=
    muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u4 rfl ls hls4 rs.prod (FracCodec.encode rs ds)
      (by omega) henc_lt hfit
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)])
      (by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_11])
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (cur + 4 * L)) := by
    rw [htpc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show mulIdx + 1 = cur + 4 * L by omega]
    exact bv_ret_base_align hcCall' (by omega) (cur + 4 * L) (by omega)
  refine ⟨t, ls',
    Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5)
      (by simp only [List.length_dropLast]; omega)
      (by simp only [List.length_dropLast]; omega),
    htpc',
    (((hreg1.trans hreg2 (fun _ h => h) (by decide)).trans hreg3 (fun _ h => h) (fun _ h => h)).trans
      hreg4 (fun _ h => h) (fun _ h => h)).trans hreg5 (fun _ h => h) (by decide),
    fun a ha => (hmem5 a ha).trans (hmem_u4 a),
    hls', hof'⟩

shrincs_block symQuad := symRun {} quadBody 0x1000#64 30
private theorem indepQuad : allPcIndep quadBody = true := rfl
private theorem presQuad : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] symQuad.res.st.regs = true := rfl

def QuadOK (st v : Nat) : Prop :=
  (smallRad.drop st).take 4 =
      [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0, smallRad.getD (st + 3) 0] ∧
    ((smallRad.drop st).take 4).prod < 2 ^ 30 ∧ st + 3 < 179 ∧ v < 2 ^ 30 ∧
    (((BitVec.ofNat 64 v &&& 127#64) <<< ((1#64).toNat % 64)) + 1#64) =
      BitVec.ofNat 64 (smallRad.getD (st + 2) 0) ∧
    ((BitVec.ofNat 64 v >>> ((7#64).toNat % 64) &&& 127#64) + 8#64) =
      BitVec.ofNat 64 (smallRad.getD (st + 1) 0) ∧
    (BitVec.ofNat 64 v >>> ((7#64).toNat % 64) >>> ((7#64).toNat % 64) &&& 255#64) =
      BitVec.ofNat 64 (smallRad.getD st 0) ∧
    (BitVec.ofNat 64 v >>> ((7#64).toNat % 64) >>> ((7#64).toNat % 64) >>>
      ((8#64).toNat % 64)) = BitVec.ofNat 64 (smallRad.getD (st + 3) 0)

instance (st v : Nat) : Decidable (QuadOK st v) := by
  unfold QuadOK
  infer_instance

theorem quad_facts : ∀ q < 9, QuadOK (143 + 4 * q) (quadPack q) := by decide +kernel

private theorem horner4_quad (a b c d r0 r1 r2 r3 : Nat) :
    ((d * r2 + c) * r1 + b) * r0 + a = a + r0 * (b + r1 * (c + r2 * (d + r3 * 0))) := by ring

private theorem prod4_quad (r0 r1 r2 r3 : Nat) :
    r3 * (r2 * r1 * r0) = [r0, r1, r2, r3].prod := by
  simp only [List.prod_cons, List.prod_nil]; ring

theorem quadGroup_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (st v cur : Nat) (hok : QuadOK st v) (hcur : K4 ≤ cur ∧ cur + 2 < K4 + 4096)
    (ds : List Nat) (hdlen : ds.length = 4)
    (hval : FracCodec.valid ((smallRad.drop st).take 4) ds = true)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) (quadCallCode v cur))
    (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur))
    (hls : Limbs38At s ls)
    (hfit : FracCodec.ofLimbs ls * ((smallRad.drop st).take 4).prod +
      FracCodec.encode ((smallRad.drop st).take 4) ds < 2 ^ 1216)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st))
    (hdigs : ∀ j < 4, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (st + j))) =
      BitVec.ofNat 64 (ds.getD j 0)) :
    ∃ t ls', Steps im s 375 507 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (cur + 3)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s t ∧
      t.getReg .x12 = s.getReg .x12 + 0xffffffffffffffe0#64 ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' =
        FracCodec.ofLimbs ls * ((smallRad.drop st).take 4).prod +
          FracCodec.encode ((smallRad.drop st).take 4) ds := by
  obtain ⟨d0, d1, d2, d3, rfl⟩ : ∃ d0 d1 d2 d3, ds = [d0, d1, d2, d3] := by
    rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
    all_goals first
      | exact ⟨_, _, _, _, rfl⟩
      | (simp only [List.length_cons, List.length_nil] at hdlen; omega)
  have hcurK : K4 ≤ cur ∧ cur + 2 < K4 + 4096 := hcur
  unfold K4 at hcurK
  have hcur' : 4 * (cur + 3) < 2 ^ 64 := by omega
  have hq := hlp.quad
  obtain ⟨hrad, hprod, hst_lt, hpk, hf2, hf1, hf0, hf3⟩ := hok
  rw [hrad] at hval hfit hprod ⊢
  have hm0' := hdigs 0 (by decide)
  have hm1' := hdigs 1 (by decide)
  have hm2' := hdigs 2 (by decide)
  have hm3' := hdigs 3 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at hm0' hm1' hm2' hm3'
  unfold quadCallCode at hc
  obtain ⟨hcLi, hcC1⟩ := CodeAt.split hc (len := 2) rfl
  obtain ⟨hqB, hqJ⟩ := CodeAt.split hq (len := 23) rfl
  have hst1 := step_li31 (rd := 10#5) (by decide) hpk hcLi s hpc
  set u1 := (s.setReg .x10 (BitVec.ofNat 64 v)).setPC
    (base + BitVec.ofNat 64 (4 * cur) + 8#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (cur + 2)) := by
    rw [hu1]; change base + BitVec.ofNat 64 (4 * cur) + 8#64 = _
    rw [show (8#64 : Word) = BitVec.ofNat 64 (4 * 2) from rfl, pc_add_off]
  have hst20 := step_callAt (cur := cur + 2) (tgt := IDX_QUADHI) (by unfold IDX_QUADHI; omega)
    (.inr ⟨by unfold IDX_QUADHI; omega, by unfold IDX_QUADHI; omega⟩) hcC1 u1 hu1pc
  have hst2 : Steps im u1 1 1 ((u1.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 2 + 1)))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_QUAD))) := by
    rw [show BitVec.ofNat 64 (4 * IDX_QUAD) = BitVec.ofNat 64 (4 * IDX_QUADHI) from by decide]
    exact hst20
  set u2 := (u1.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 2 + 1)))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_QUAD)) with hu2
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hu1,
      MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 v := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx12]
  have hu2_31 : u2.getReg .x31 = base + BitVec.ofNat 64 (4 * (cur + 2 + 1)) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hreg2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s u2 :=
    (((setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31]) (by decide) s _).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)).trans
      (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31]) (by decide) u1 _)
      (fun _ h => h) (fun _ h => h)).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have ha0 : (BitVec.ofNat 64 (0x1a20 + 8 * st)).toNat = 0x1a20 + 8 * st := bv_ofNat_toNat_of_lt (by omega)
  have ha8 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64).toNat = 0x1a20 + 8 * (st + 1) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  have ha16 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64).toNat = 0x1a20 + 8 * (st + 2) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  have ha24 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64).toNat = 0x1a20 + 8 * (st + 3) := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hobl : symQuad.res.obligs u2 := by
    simp only [Result.obligs, symQuad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu2_12, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [ha0]; unfold MEMORY_BYTES; omega) (by rw [ha0]; omega),
      accessValid_of_nat _ 8 (by rw [ha8]; unfold MEMORY_BYTES; omega) (by rw [ha8]; omega),
      accessValid_of_nat _ 8 (by rw [ha16]; unfold MEMORY_BYTES; omega) (by rw [ha16]; omega),
      accessValid_of_nat _ 8 (by rw [ha24]; unfold MEMORY_BYTES; omega) (by rw [ha24]; omega)⟩
  have hst3 := symRun_reloc symQuad indepQuad hqB u2 rfl hobl
  set u3 := symQuad.res.st.toState u2
    (symQuad.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * IDX_QUAD)) - 0x1000#64)) with hu3
  have hreg3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] u2 u3 := SymState.regsPreserved presQuad u2 _
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * (IDX_QUAD + 23)) := by
    simp only [hu3, SymState.toState_pc, symQuad.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_QUAD)) _ _ (by decide)
  have hm0 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st)) = BitVec.ofNat 64 d0 := by rw [hmem2]; exact hm0'
  have hm1 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64) = BitVec.ofNat 64 d1 := by
    rw [hmem2, show BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 1)) from by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1]
    exact hm1'
  have hm2 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64) = BitVec.ofNat 64 d2 := by
    rw [hmem2, show BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 2)) from by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 1]
    exact hm2'
  have hm3 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64) = BitVec.ofNat 64 d3 := by
    rw [hmem2, show BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 3)) from by
      rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]; congr 1]
    exact hm3'
  have hu3_12 : u3.getReg .x12 = s.getReg .x12 + 0xffffffffffffffe0#64 := by
    simp only [hu3, SymState.toState_getReg, symQuad.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2_12, hu2_10, BitVec.add_zero, hm0, hm1, hm2, hm3]
    rw [hx12]
  have hu3_10 : u3.getReg .x10 =
      BitVec.ofNat 64 [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0, smallRad.getD (st + 3) 0].prod := by
    simp only [hu3, SymState.toState_getReg, symQuad.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2_12, hu2_10, BitVec.add_zero, hm0, hm1, hm2, hm3]
    rw [hf2, hf1, hf0, hf3]
    simp only [← BitVec.ofNat_mul]
    exact congrArg (BitVec.ofNat 64) (prod4_quad _ _ _ _)
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64
      (FracCodec.encode [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0, smallRad.getD (st + 3) 0] [d0, d1, d2, d3]) := by
    simp only [hu3, SymState.toState_getReg, symQuad.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2_12, hu2_10, BitVec.add_zero, hm0, hm1, hm2, hm3]
    rw [hf2, hf1, hf0]
    simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add, FracCodec.encode]
    exact congrArg (BitVec.ofNat 64) (horner4_quad d0 d1 d2 d3 _ _ _ _)
  have hu3_31 : u3.getReg .x31 = base + BitVec.ofNat 64 (4 * (cur + 2 + 1)) := by
    rw [hreg3 .x31 (by decide), hu2_31]
  have hst40 := step_jumpAt (cur := IDX_QUAD + 23) (tgt := IDX_MULHI) (by decide) (by decide) hqJ u3 hu3pc
  have hst4 : Steps im u3 1 1 (u3.setPC (base - BitVec.ofNat 64 (4 * 4611686018427386630))) := by
    rw [BitVec.sub_eq_add_neg,
      show (-(BitVec.ofNat 64 (4 * 4611686018427386630)) : Word) = BitVec.ofNat 64 (4 * IDX_MULHI) from by decide]
    exact hst40
  set u4 := u3.setPC (base - BitVec.ofNat 64 (4 * 4611686018427386630)) with hu4
  have hreg4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] u3 u4 :=
    setPC_regsPreserved _ _ _
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
    rw [hu4, MachineState.getMem_setPC, hmem3, hmem2]
  have hls4 : Limbs38At u4 ls := ⟨hls.1, hls.2.1, fun i hi => by rw [hmem4]; exact hls.2.2 i hi⟩
  obtain ⟨t, ls', hst6, htpc, hreg6, hmem6, hls', hof'⟩ :=
    muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u4 rfl ls hls4
      [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0, smallRad.getD (st + 3) 0].prod
      (FracCodec.encode [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0,
        smallRad.getD (st + 3) 0] [d0, d1, d2, d3])
      (by omega) (lt_trans (FracCodec.encode_lt hval) (by omega)) hfit
      (by rw [hu4, MachineState.getReg_setPC, hu3_10])
      (by rw [hu4, MachineState.getReg_setPC, hu3_11])
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (cur + 3)) := by
    rw [htpc, hu4, MachineState.getReg_setPC, hu3_31]
    exact bv_ret_base_align hcLi (by omega) (cur + 3) (by omega)
  refine ⟨t, ls',
    Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst6)
      (by simp [symQuad.res]) (by simp [symQuad.res]),
    htpc',
    (((hreg2.trans hreg3 (fun _ h => h) (by decide)).trans hreg4 (fun _ h => h) (fun _ h => h)).trans
      hreg6 (fun _ h => h) (by decide)),
    ?_, fun a ha => (hmem6 a ha).trans (hmem4 a), hls', hof'⟩
  rw [hreg6 .x12 (by decide), hu4, MachineState.getReg_setPC, hu3_12]

theorem quad61_mod_facts : (∀ q, 1 ≤ q → q ≤ 7 → (quadPack q) % 4096 = 4035) ∧
    (quadPackAt 11) % 4096 = 4035 := by decide +kernel

private theorem lui_sub61_eq {v : Nat} (hv : v < 2 ^ 30) (hmod : v % 4096 = 4035) :
    (((BitVec.ofNat 20 ((v + 61) / 4096)).zeroExtend 32 <<< 12).signExtend 64) +
      signExtend12 0xfc3#12 = BitVec.ofNat 64 v := by
  set hi := (v + 61) / 4096
  have hhi_lt : hi < 2 ^ 19 := by omega
  have hhi_eq : hi * 4096 = v + 61 := by omega
  have hhi32 : ((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12) = BitVec.ofNat 32 (hi * 4096) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : hi < 2 ^ 20), Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : hi * 2 ^ 12 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : hi * 4096 < 2 ^ 32)]
    omega
  have hhi64 : (((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).signExtend 64) =
      BitVec.ofNat 64 (hi * 4096) := by
    rw [hhi32]
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    simp only [BitVec.getLsbD_signExtend, hi64, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
    by_cases h32 : i < 32
    · simp [h32]
    · have hmsb : (BitVec.ofNat 32 (hi * 4096)).msb = false := by
        rw [BitVec.msb_eq_decide]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hi * 4096 < 2 ^ 32)]
        exact decide_eq_false (by omega)
      have htb : (hi * 4096).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : hi * 4096 < 2 ^ 31)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 31 ≤ i)))
      simp [h32, hmsb, htb]
  rw [hhi64, hhi_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : v + 61 < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : v < 2 ^ 64),
    show (signExtend12 0xfc3#12).toNat = 2 ^ 64 - 61 from by decide]
  omega

theorem quad61Group_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (h61 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_QUAD61)) quad61Code)
    (st v cur : Nat) (hok : QuadOK st v) (hmod : v % 4096 = 4035)
    (hcur : K4 ≤ cur ∧ cur + 1 < IDX_QUAD61)
    (ds : List Nat) (hdlen : ds.length = 4)
    (hval : FracCodec.valid ((smallRad.drop st).take 4) ds = true)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) (quad61CallCode v cur))
    (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur))
    (hls : Limbs38At s ls)
    (hfit : FracCodec.ofLimbs ls * ((smallRad.drop st).take 4).prod +
      FracCodec.encode ((smallRad.drop st).take 4) ds < 2 ^ 1216)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st))
    (hdigs : ∀ j < 4, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (st + j))) =
      BitVec.ofNat 64 (ds.getD j 0)) :
    ∃ t ls', Steps im s 376 508 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (cur + 2)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s t ∧
      t.getReg .x12 = s.getReg .x12 + 0xffffffffffffffe0#64 ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' =
        FracCodec.ofLimbs ls * ((smallRad.drop st).take 4).prod +
          FracCodec.encode ((smallRad.drop st).take 4) ds := by
  obtain ⟨d0, d1, d2, d3, rfl⟩ : ∃ d0 d1 d2 d3, ds = [d0, d1, d2, d3] := by
    rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
    all_goals first
      | exact ⟨_, _, _, _, rfl⟩
      | (simp only [List.length_cons, List.length_nil] at hdlen; omega)
  have hcurK : K4 ≤ cur ∧ cur + 1 < IDX_QUAD61 := hcur
  unfold K4 IDX_QUAD61 at hcurK
  have hq := hlp.quad
  obtain ⟨hrad, hprod, hst_lt, hpk, hf2, hf1, hf0, hf3⟩ := hok
  rw [hrad] at hval hfit hprod ⊢
  have hm0' := hdigs 0 (by decide)
  have hm1' := hdigs 1 (by decide)
  have hm2' := hdigs 2 (by decide)
  have hm3' := hdigs 3 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at hm0' hm1' hm2' hm3'
  unfold quad61CallCode at hc
  obtain ⟨hcLui, hcC1⟩ := CodeAt.split hc (len := 1) rfl
  unfold quad61Code at h61
  obtain ⟨h61Addi, h61Jmp⟩ := CodeAt.split h61 (len := 1) rfl
  obtain ⟨hqB, hqJ⟩ := CodeAt.split hq (len := 23) rfl
  have hst1 := step_lui hcLui s hpc
  set u1 := (s.setReg .x10 (((BitVec.ofNat 20 ((v + 61) / 4096)).zeroExtend 32 <<< 12).signExtend 64)).setPC
    (base + BitVec.ofNat 64 (4 * cur) + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [hu1]; exact pc_add4 base cur
  have hst2a := step_callAt (cur := cur + 1) (tgt := IDX_QUAD61) (by unfold IDX_QUAD61; omega)
    (.inl (by unfold IDX_QUAD61; omega)) hcC1 u1 hu1pc
  set u2a := (u1.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 1 + 1)))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_QUAD61)) with hu2a
  have hst2b := step_addi h61Addi u2a rfl
  set u2b := (u2a.setReg .x10 (u2a.getReg .x10 + signExtend12 0xfc3#12)).setPC
    (base + BitVec.ofNat 64 (4 * IDX_QUAD61) + 4#64) with hu2b
  have hu2bpc : u2b.pc = base + BitVec.ofNat 64 (4 * (IDX_QUAD61 + 1)) := by
    rw [hu2b]; exact pc_add4 base IDX_QUAD61
  have hst2c0 := step_jumpAt (cur := IDX_QUAD61 + 1) (tgt := IDX_QUADHI) (by decide) (by decide) h61Jmp u2b hu2bpc
  have hst2c : Steps im u2b 1 1 (u2b.setPC (base + BitVec.ofNat 64 (4 * IDX_QUAD))) := by
    rw [show BitVec.ofNat 64 (4 * IDX_QUAD) = BitVec.ofNat 64 (4 * IDX_QUADHI) from by decide]
    exact hst2c0
  set u2 := u2b.setPC (base + BitVec.ofNat 64 (4 * IDX_QUAD)) with hu2
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, hu2b, MachineState.getMem_setPC, MachineState.getMem_setReg,
      hu2a, MachineState.getMem_setPC, MachineState.getMem_setReg,
      hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 v := by
    rw [hu2, MachineState.getReg_setPC, hu2b, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide), hu2a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide)]
    exact lui_sub61_eq hpk hmod
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st) := by
    rw [hu2, MachineState.getReg_setPC, hu2b, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx12]
  have hu2_31 : u2.getReg .x31 = base + BitVec.ofNat 64 (4 * (cur + 1 + 1)) := by
    rw [hu2, MachineState.getReg_setPC, hu2b, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2a, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide)]
  have hreg2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s u2 :=
    (((((((setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31]) (by decide) s _).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)).trans
      (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31]) (by decide) u1 _)
      (fun _ h => h) (fun _ h => h)).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)).trans
      (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31]) (by decide) u2a _)
      (fun _ h => h) (fun _ h => h)).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h))
  have ha0 : (BitVec.ofNat 64 (0x1a20 + 8 * st)).toNat = 0x1a20 + 8 * st := bv_ofNat_toNat_of_lt (by omega)
  have ha8 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64).toNat = 0x1a20 + 8 * (st + 1) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  have ha16 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64).toNat = 0x1a20 + 8 * (st + 2) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  have ha24 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64).toNat = 0x1a20 + 8 * (st + 3) := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hobl : symQuad.res.obligs u2 := by
    simp only [Result.obligs, symQuad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu2_12, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [ha0]; unfold MEMORY_BYTES; omega) (by rw [ha0]; omega),
      accessValid_of_nat _ 8 (by rw [ha8]; unfold MEMORY_BYTES; omega) (by rw [ha8]; omega),
      accessValid_of_nat _ 8 (by rw [ha16]; unfold MEMORY_BYTES; omega) (by rw [ha16]; omega),
      accessValid_of_nat _ 8 (by rw [ha24]; unfold MEMORY_BYTES; omega) (by rw [ha24]; omega)⟩
  have hst3 := symRun_reloc symQuad indepQuad hqB u2 rfl hobl
  set u3 := symQuad.res.st.toState u2
    (symQuad.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * IDX_QUAD)) - 0x1000#64)) with hu3
  have hreg3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] u2 u3 := SymState.regsPreserved presQuad u2 _
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * (IDX_QUAD + 23)) := by
    simp only [hu3, SymState.toState_pc, symQuad.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_QUAD)) _ _ (by decide)
  have hm0 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st)) = BitVec.ofNat 64 d0 := by rw [hmem2]; exact hm0'
  have hm1 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64) = BitVec.ofNat 64 d1 := by
    rw [hmem2, show BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 1)) from by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1]
    exact hm1'
  have hm2 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64) = BitVec.ofNat 64 d2 := by
    rw [hmem2, show BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 2)) from by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 1]
    exact hm2'
  have hm3 : u2.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64) = BitVec.ofNat 64 d3 := by
    rw [hmem2, show BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 3)) from by
      rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]; congr 1]
    exact hm3'
  have hu3_12 : u3.getReg .x12 = s.getReg .x12 + 0xffffffffffffffe0#64 := by
    simp only [hu3, SymState.toState_getReg, symQuad.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2_12, hu2_10, BitVec.add_zero, hm0, hm1, hm2, hm3]
    rw [hx12]
  have hu3_10 : u3.getReg .x10 =
      BitVec.ofNat 64 [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0, smallRad.getD (st + 3) 0].prod := by
    simp only [hu3, SymState.toState_getReg, symQuad.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2_12, hu2_10, BitVec.add_zero, hm0, hm1, hm2, hm3]
    rw [hf2, hf1, hf0, hf3]
    simp only [← BitVec.ofNat_mul]
    exact congrArg (BitVec.ofNat 64) (prod4_quad _ _ _ _)
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64
      (FracCodec.encode [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0, smallRad.getD (st + 3) 0] [d0, d1, d2, d3]) := by
    simp only [hu3, SymState.toState_getReg, symQuad.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2_12, hu2_10, BitVec.add_zero, hm0, hm1, hm2, hm3]
    rw [hf2, hf1, hf0]
    simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add, FracCodec.encode]
    exact congrArg (BitVec.ofNat 64) (horner4_quad d0 d1 d2 d3 _ _ _ _)
  have hu3_31 : u3.getReg .x31 = base + BitVec.ofNat 64 (4 * (cur + 1 + 1)) := by
    rw [hreg3 .x31 (by decide), hu2_31]
  have hst40 := step_jumpAt (cur := IDX_QUAD + 23) (tgt := IDX_MULHI) (by decide) (by decide) hqJ u3 hu3pc
  have hst4 : Steps im u3 1 1 (u3.setPC (base - BitVec.ofNat 64 (4 * 4611686018427386630))) := by
    rw [BitVec.sub_eq_add_neg,
      show (-(BitVec.ofNat 64 (4 * 4611686018427386630)) : Word) = BitVec.ofNat 64 (4 * IDX_MULHI) from by decide]
    exact hst40
  set u4 := u3.setPC (base - BitVec.ofNat 64 (4 * 4611686018427386630)) with hu4
  have hreg4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] u3 u4 :=
    setPC_regsPreserved _ _ _
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
    rw [hu4, MachineState.getMem_setPC, hmem3, hmem2]
  have hls4 : Limbs38At u4 ls := ⟨hls.1, hls.2.1, fun i hi => by rw [hmem4]; exact hls.2.2 i hi⟩
  obtain ⟨t, ls', hst6, htpc, hreg6, hmem6, hls', hof'⟩ :=
    muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u4 rfl ls hls4
      [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0, smallRad.getD (st + 3) 0].prod
      (FracCodec.encode [smallRad.getD st 0, smallRad.getD (st + 1) 0, smallRad.getD (st + 2) 0,
        smallRad.getD (st + 3) 0] [d0, d1, d2, d3])
      (by omega) (lt_trans (FracCodec.encode_lt hval) (by omega)) hfit
      (by rw [hu4, MachineState.getReg_setPC, hu3_10])
      (by rw [hu4, MachineState.getReg_setPC, hu3_11])
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (cur + 2)) := by
    rw [htpc, hu4, MachineState.getReg_setPC, hu3_31]
    exact bv_ret_base_align hcLui (by omega) (cur + 2) (by omega)
  refine ⟨t, ls',
    Steps.of_eq ((((((hst1.trans hst2a).trans hst2b).trans hst2c).trans hst3).trans hst4).trans hst6)
      (by simp [symQuad.res]) (by simp [symQuad.res]),
    htpc',
    (((hreg2.trans hreg3 (fun _ h => h) (by decide)).trans hreg4 (fun _ h => h) (fun _ h => h)).trans
      hreg6 (fun _ h => h) (by decide)),
    ?_, fun a ha => (hmem6 a ha).trans (hmem4 a), hls', hof'⟩
  rw [hreg6 .x12 (by decide), hu4, MachineState.getReg_setPC, hu3_12]

theorem bv_add_neg32q (a : Nat) :
    BitVec.ofNat 64 (a + 32) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 a := by
  rw [show BitVec.ofNat 64 (a + 32) = BitVec.ofNat 64 a + 32#64 from by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add],
    BitVec.add_assoc, show (32#64 : Word) + 0xffffffffffffffe0#64 = 0#64 from rfl, BitVec.add_zero]

theorem pathQuadsMid_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (h61 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_QUAD61)) quad61Code)
    (p : ParsedSig) (henc : Encodable p) :
    ∀ (n : Nat) (_hn : n ≤ 7) (ls : List Nat) (s : MachineState),
      CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 80))) (pathQuadsMid n) →
      s.pc = base + BitVec.ofNat 64 (4 * (K4 + 80)) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 171) →
      AllSmallDigsAt s p →
      Limbs38At s ls →
      FracCodec.ofLimbs ls =
        FracCodec.encode (smallRad.drop 175) ((smallDigits p).drop 175) →
      ∃ t ls', Steps im s (376 * n) (508 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (K4 + 80 + 2 * n)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s t ∧
        t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (171 - 4 * n)) ∧
        MemEqOutside [(0x1800, 0x1930)] s t ∧
        Limbs38At t ls' ∧
        FracCodec.ofLimbs ls' =
          FracCodec.encode (smallRad.drop (175 - 4 * n)) ((smallDigits p).drop (175 - 4 * n)) := by
  intro n
  induction n with
  | zero =>
    intro _ ls s _ hpc hx12 _ hls hof
    exact ⟨s, ls, Steps.refl _, hpc, RegsPreserved.refl _ _, hx12, MemEqOutside.refl _ _, hls, hof⟩
  | succ n ih =>
    intro hn ls s hc hpc hx12 hdigs hls hof
    unfold pathQuadsMid at hc
    obtain ⟨hcPre, hcLast⟩ := CodeAt.split hc (len := 2 * n) (pathQuadsMid_len n)
    obtain ⟨u, ls1, hst1, hupc, hreg1, hu12, hmem1, hls1, hof1⟩ :=
      ih (by omega) ls s hcPre hpc hx12 hdigs hls hof
    have hst_eq : 143 + 4 * (7 - n) + 4 = 175 - 4 * n := by omega
    have hst_eq2 : 143 + 4 * (7 - n) = 175 - 4 * (n + 1) := by omega
    have hdlen : (((smallDigits p).drop (143 + 4 * (7 - n))).take 4).length = 4 := by
      simp [List.length_take, List.length_drop, smallDigits_len]; omega
    have hval : FracCodec.valid ((smallRad.drop (143 + 4 * (7 - n))).take 4)
        (((smallDigits p).drop (143 + 4 * (7 - n))).take 4) = true :=
      valid_take (valid_drop (smallDigits_valid henc) (143 + 4 * (7 - n))) 4
    have hsplit := encode_drop_split p (143 + 4 * (7 - n)) 4 (by omega)
    rw [hst_eq] at hsplit
    have hfit : FracCodec.ofLimbs ls1 * ((smallRad.drop (143 + 4 * (7 - n))).take 4).prod +
        FracCodec.encode ((smallRad.drop (143 + 4 * (7 - n))).take 4)
          (((smallDigits p).drop (143 + 4 * (7 - n))).take 4) < 2 ^ 1216 := by
      rw [hof1, ← hsplit]
      exact lt_trans (encode_drop_lt henc (143 + 4 * (7 - n))) pow_small_lt_1216
    have hdigs_u : ∀ j < 4, u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + 4 * (7 - n) + j))) =
        BitVec.ofNat 64 ((((smallDigits p).drop (143 + 4 * (7 - n))).take 4).getD j 0) := by
      intro j hj4
      have ha : (BitVec.ofNat 64 (0x1a20 + 8 * (143 + 4 * (7 - n) + j))).toNat =
          0x1a20 + 8 * (143 + 4 * (7 - n) + j) := bv_ofNat_toNat_of_lt (by omega)
      rw [hmem1 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega),
        hdigs (143 + 4 * (7 - n) + j) (by omega)]
      apply congrArg (BitVec.ofNat 64)
      rw [List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega),
        List.getD_eq_getElem _ _ (by omega), List.getElem_take, List.getElem_drop]
    obtain ⟨t, ls2, hst2, htpc, hreg2, ht12, hmem2, hls2, hof2⟩ :=
      quad61Group_run hlp h61 (143 + 4 * (7 - n)) (quadPack (7 - n)) (K4 + 80 + 2 * n)
        (quad_facts (7 - n) (by omega)) (quad61_mod_facts.1 (7 - n) (by omega) (by omega))
        ⟨by omega, by unfold K4 IDX_QUAD61; omega⟩ _ hdlen hval hcLast ls1 u hupc hls1 hfit
        (by rw [hu12]; exact congrArg (BitVec.ofNat 64) (by omega)) hdigs_u
    refine ⟨t, ls2,
      Steps.of_eq (hst1.trans hst2) (by omega) (by omega),
      by rw [htpc, show K4 + 80 + 2 * n + 2 = K4 + 80 + 2 * (n + 1) by omega],
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
      ?_, hmem1.trans hmem2, hls2, ?_⟩
    · rw [ht12, hu12, show 0x1a20 + 8 * (171 - 4 * n) = 0x1a20 + 8 * (171 - 4 * (n + 1)) + 32 by omega]
      exact bv_add_neg32q _
    · rw [hof2, hof1, ← hsplit, hst_eq2]

theorem pathQuads_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (h61 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_QUAD61)) quad61Code)
    (p : ParsedSig) (henc : Encodable p)
    (ls : List Nat) (s : MachineState)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 76))) pathQuadsCode)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * (K4 + 76)))
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hdigs : AllSmallDigsAt s p)
    (hls : Limbs38At s ls)
    (h0 : FracCodec.ofLimbs ls = 0) :
    ∃ t ls', Steps im s 3383 4571 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (K4 + 97)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s t ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 139) ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' =
        FracCodec.encode (smallRad.drop 143) ((smallDigits p).drop 143) := by
  unfold pathQuadsCode at hc
  obtain ⟨hc123, hcQ0⟩ := CodeAt.split hc (len := 18) (by
    have hq3 : (quadCallCode (quadPack 8) (K4 + 77)).length = 3 := rfl
    simp only [List.length_append, List.length_cons, List.length_nil, hq3, pathQuadsMid_len])
  obtain ⟨hc12, hcMid⟩ := CodeAt.split hc123 (len := 4) (by
    have hq3 : (quadCallCode (quadPack 8) (K4 + 77)).length = 3 := rfl
    simp only [List.length_append, List.length_cons, List.length_nil, hq3])
  obtain ⟨hcInit, hcQ8⟩ := CodeAt.split hc12 (len := 1) rfl
  have hst0 := step_addi hcInit s hpc
  set u0 := (s.setReg .x12 (s.getReg .x14 + signExtend12 (BitVec.ofNat 12 1400))).setPC
    (base + BitVec.ofNat 64 (4 * (K4 + 76)) + 4#64) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * (K4 + 77)) := by rw [hu0]; exact pc_add4 base (K4 + 76)
  have hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 175) := by
    rw [hu0, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hx14,
      signExtend12_ofNat_lt (by decide)]; decide
  have hreg0 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s u0 :=
    (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31]) (by decide) s _).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := fun a => by
    rw [hu0, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hd8len : (((smallDigits p).drop 175).take 4).length = 4 := by
    simp [List.length_take, List.length_drop, smallDigits_len]
  have hd179 : smallRad.drop 179 = [] := List.drop_eq_nil_of_le (by rw [smallRad_length])
  have hsp8 : FracCodec.encode (smallRad.drop 175) ((smallDigits p).drop 175) =
      FracCodec.encode ((smallRad.drop 175).take 4) (((smallDigits p).drop 175).take 4) := by
    have h := encode_drop_split p 175 4 (by decide)
    rw [show 175 + 4 = 179 from rfl, hd179] at h
    simpa [FracCodec.encode] using h
  obtain ⟨u1, ls1, hst1, hu1pc, hreg1, hu1_12, hmem1, hls1, hof1⟩ :=
    quadGroup_run hlp 175 (quadPack 8) (K4 + 77) (quad_facts 8 (by decide)) ⟨by omega, by omega⟩
      _ hd8len (valid_take (valid_drop (smallDigits_valid henc) 175) 4)
      hcQ8 ls u0 hu0pc ⟨hls.1, hls.2.1, fun i hi => by rw [hmem0]; exact hls.2.2 i hi⟩
      (by rw [h0, Nat.zero_mul, Nat.zero_add, ← hsp8]; exact lt_trans (encode_drop_lt henc 175) pow_small_lt_1216)
      hu0_12 (fun j hj => by
        rw [hmem0, hdigs (175 + j) (by omega)]
        apply congrArg (BitVec.ofNat 64)
        rw [List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega),
          List.getD_eq_getElem _ _ (by omega), List.getElem_take, List.getElem_drop])
  rw [h0, Nat.zero_mul, Nat.zero_add, ← hsp8] at hof1
  have hu1_12' : u1.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 171) := by
    rw [hu1_12, hu0_12, show 0x1a20 + 8 * 175 = 0x1a20 + 8 * 171 + 32 by omega]; exact bv_add_neg32q _
  have hdigs1 : AllSmallDigsAt u1 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem1 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega),
      hmem0, hdigs k hk]
  obtain ⟨u2, ls2, hst2, hu2pc, hreg2, hu2_12, hmem2, hls2, hof2⟩ :=
    pathQuadsMid_run hlp h61 p henc 7 le_rfl ls1 u1 hcMid hu1pc hu1_12' hdigs1 hls1 hof1
  have hdigs2 : AllSmallDigsAt u2 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem2 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega),
      hdigs1 k hk]
  have hd0len : (((smallDigits p).drop 143).take 4).length = 4 := by
    simp [List.length_take, List.length_drop, smallDigits_len]
  have hsp0 := encode_drop_split p 143 4 (by decide)
  obtain ⟨t, ls3, hst3, htpc, hreg3, ht12, hmem3, hls3, hof3⟩ :=
    quadGroup_run hlp 143 (quadPack 0) (K4 + 94) (quad_facts 0 (by decide)) ⟨by omega, by omega⟩
      _ hd0len (valid_take (valid_drop (smallDigits_valid henc) 143) 4)
      hcQ0 ls2 u2 hu2pc hls2
      (by rw [hof2, ← hsp0]; exact lt_trans (encode_drop_lt henc 143) pow_small_lt_1216)
      hu2_12 (fun j hj => by
        rw [hdigs2 (143 + j) (by omega)]
        apply congrArg (BitVec.ofNat 64)
        rw [List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega),
          List.getD_eq_getElem _ _ (by omega), List.getElem_take, List.getElem_drop])
  refine ⟨t, ls3,
    Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) (by decide) (by decide),
    htpc,
    ((hreg0.trans hreg1 (fun _ h => h) (fun _ h => h)).trans hreg2 (fun _ h => h) (fun _ h => h)).trans
      hreg3 (fun _ h => h) (fun _ h => h),
    ?_,
    fun a ha => (hmem3 a ha).trans ((hmem2 a ha).trans ((hmem1 a ha).trans (hmem0 a))),
    hls3, by rw [hof3, hof2, ← hsp0]⟩
  rw [ht12, hu2_12, show 0x1a20 + 8 * 143 = 0x1a20 + 8 * 139 + 32 by omega]; exact bv_add_neg32q _

shrincs_block symSeg4CInit := symRun {} seg4_cinit 0x1000#64 6
private theorem indepSeg4CInit : allPcIndep seg4_cinit = true := rfl
private theorem presSeg4CInit : regFilePreserved [.x30] symSeg4CInit.res.st.regs = true := rfl

shrincs_block symSeg4CTail := symRun {} seg4_ctail 0x1000#64 6
private theorem indepSeg4CTail : allPcIndep seg4_ctail = true := rfl
private theorem presSeg4CTail : regFilePreserved [.x30] symSeg4CTail.res.st.regs = true := rfl

private theorem bv_add_neg1_succ (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
    BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

theorem chain_facts : ∀ j < 33, QuadOK (11 + 4 * j) (quadPackAt 11) := by decide +kernel

theorem h1_facts : QuadOK 7 (quadPackAt 7) := by decide +kernel

theorem stage4_chains_loop_run {im : Image} {base : Word}
    (hcQ : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 98))) (quad61CallCode (quadPackAt 11) (K4 + 98)))
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 100))) seg4_ctail)
    (hlp : HelpersAt im base)
    (h61 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_QUAD61)) quad61Code)
    (p : ParsedSig) (henc : Encodable p) :
    ∀ (rem : Nat) (_hrem : rem < 33) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * (K4 + 98)) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (11 + 4 * rem)) →
      s.getReg .x30 = BitVec.ofNat 64 (rem + 1) →
      AllSmallDigsAt s p →
      Limbs38At s ls →
      FracCodec.ofLimbs ls =
        FracCodec.encode (smallRad.drop (11 + 4 * (rem + 1))) ((smallDigits p).drop (11 + 4 * (rem + 1))) →
      ∃ t ls', Steps im s (378 * (rem + 1)) (510 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (K4 + 102)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
        t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 7) ∧
        MemEqOutside [(0x1800, 0x1930)] s t ∧
        Limbs38At t ls' ∧
        FracCodec.ofLimbs ls' =
          FracCodec.encode (smallRad.drop 11) ((smallDigits p).drop 11) := by
  have hbody : ∀ (rem : Nat) (_ : rem < 33) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * (K4 + 98)) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (11 + 4 * rem)) →
      AllSmallDigsAt s p →
      Limbs38At s ls →
      FracCodec.ofLimbs ls =
        FracCodec.encode (smallRad.drop (11 + 4 * (rem + 1))) ((smallDigits p).drop (11 + 4 * (rem + 1))) →
      ∃ w ls', Steps im s 376 508 w ∧
        w.pc = base + BitVec.ofNat 64 (4 * (K4 + 100)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s w ∧
        w.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (11 + 4 * rem)) + 0xffffffffffffffe0#64 ∧
        MemEqOutside [(0x1800, 0x1930)] s w ∧
        Limbs38At w ls' ∧
        FracCodec.ofLimbs ls' =
          FracCodec.encode (smallRad.drop (11 + 4 * rem)) ((smallDigits p).drop (11 + 4 * rem)) := by
    intro rem hrem ls s hpc hx12 hdigs hls hof
    have hst_eq : 11 + 4 * rem + 4 = 11 + 4 * (rem + 1) := by omega
    have hdlen : (((smallDigits p).drop (11 + 4 * rem)).take 4).length = 4 := by
      simp [List.length_take, List.length_drop, smallDigits_len]; omega
    have hval : FracCodec.valid ((smallRad.drop (11 + 4 * rem)).take 4)
        (((smallDigits p).drop (11 + 4 * rem)).take 4) = true :=
      valid_take (valid_drop (smallDigits_valid henc) (11 + 4 * rem)) 4
    have hsplit := encode_drop_split p (11 + 4 * rem) 4 (by omega)
    rw [hst_eq] at hsplit
    have hfit : FracCodec.ofLimbs ls * ((smallRad.drop (11 + 4 * rem)).take 4).prod +
        FracCodec.encode ((smallRad.drop (11 + 4 * rem)).take 4)
          (((smallDigits p).drop (11 + 4 * rem)).take 4) < 2 ^ 1216 := by
      rw [hof, ← hsplit]
      exact lt_trans (encode_drop_lt henc (11 + 4 * rem)) pow_small_lt_1216
    have hdigs_s : ∀ j < 4, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (11 + 4 * rem + j))) =
        BitVec.ofNat 64 ((((smallDigits p).drop (11 + 4 * rem)).take 4).getD j 0) := by
      intro j hj4
      rw [hdigs (11 + 4 * rem + j) (by omega)]
      apply congrArg (BitVec.ofNat 64)
      rw [List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega),
        List.getD_eq_getElem _ _ (by omega),
        List.getElem_take, List.getElem_drop]
    obtain ⟨w, ls', hst1, hwpc, hreg1, hw12, hmem1, hls', hof'⟩ :=
      quad61Group_run hlp h61 (11 + 4 * rem) (quadPackAt 11) (K4 + 98) (chain_facts rem hrem)
        quad61_mod_facts.2 ⟨by omega, by unfold K4 IDX_QUAD61; omega⟩ _ hdlen hval hcQ ls s hpc hls hfit hx12 hdigs_s
    exact ⟨w, ls', hst1, hwpc, hreg1, by rw [hw12, hx12], hmem1, hls', by rw [hof', hof, ← hsplit]⟩
  intro rem
  induction rem with
  | zero =>
    intro hrem ls s hpc hx12 hx30 hdigs hls hof
    obtain ⟨w, ls', hst1, hwpc, hreg1, hw12, hmem1, hls', hof'⟩ := hbody 0 hrem ls s hpc hx12 hdigs hls hof
    have hw30 : w.getReg .x30 = 1#64 := by
      rw [hreg1 .x30 (by decide), hx30]
    have hst2 := symRun_reloc symSeg4CTail indepSeg4CTail hcTail w hwpc
      (by simp [Result.obligs, symSeg4CTail.res, Oblig.all])
    set t := symSeg4CTail.res.st.toState w
      (symSeg4CTail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * (K4 + 100))) - 0x1000#64)) with ht
    have hreg2 : RegsPreserved [.x30] w t := SymState.regsPreserved presSeg4CTail w _
    have hmem2 : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * (K4 + 102)) := by
      simp only [ht, SymState.toState_pc, symSeg4CTail.res, E.eval, BinOp.eval, CmpOp.eval, hw30]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 100))) _ _ (by decide)
    exact ⟨t, ls',
      Steps.of_eq (hst1.trans hst2) (by simp [symSeg4CTail.res]) (by simp [symSeg4CTail.res]),
      htpc, hreg1.trans hreg2 (by decide) (by decide),
      (hreg2 .x12 (by decide)).trans (hw12.trans (by decide)),
      fun a ha => by rw [hmem2 a]; exact hmem1 a ha,
      ⟨hls'.1, hls'.2.1, fun i hi => by rw [hmem2]; exact hls'.2.2 i hi⟩, hof'⟩
  | succ rem' ih =>
    intro hrem ls s hpc hx12 hx30 hdigs hls hof
    obtain ⟨w, ls1, hst1, hwpc, hreg1, hw12, hmem1, hls1, hof1⟩ :=
      hbody (rem' + 1) hrem ls s hpc hx12 hdigs hls hof
    have hw30 : w.getReg .x30 = BitVec.ofNat 64 (rem' + 1 + 1) := by
      rw [hreg1 .x30 (by decide), hx30]
    have hst2 := symRun_reloc symSeg4CTail indepSeg4CTail hcTail w hwpc
      (by simp [Result.obligs, symSeg4CTail.res, Oblig.all])
    set s' := symSeg4CTail.res.st.toState w
      (symSeg4CTail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * (K4 + 100))) - 0x1000#64)) with hs'
    have hreg2 : RegsPreserved [.x30] w s' := SymState.regsPreserved presSeg4CTail w _
    have hmem2 : ∀ a, s'.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hdec30 : BitVec.ofNat 64 (rem' + 1 + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem' + 1) :=
      bv_add_neg1_succ (rem' + 1)
    have hne0 : (BitVec.ofNat 64 (rem' + 1) != 0#64) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq; have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at this; omega
    have hs'pc : s'.pc = base + BitVec.ofNat 64 (4 * (K4 + 98)) := by
      simp only [hs', SymState.toState_pc, symSeg4CTail.res, E.eval, BinOp.eval, CmpOp.eval,
        hw30, hdec30, hne0, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 100))) _ _ (by decide)
    have hmem_step : MemEqOutside [(0x1800, 0x1930)] s s' := fun a ha => by
      rw [hmem2 a]; exact hmem1 a ha
    have hdigs' : AllSmallDigsAt s' p := fun k hk => by
      have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
      rw [hmem_step _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
      exact hdigs k hk
    have hs'12 : s'.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (11 + 4 * rem')) := by
      rw [hreg2 .x12 (by decide), hw12,
        show 0x1a20 + 8 * (11 + 4 * (rem' + 1)) = 0x1a20 + 8 * (11 + 4 * rem') + 32 by omega]
      exact bv_add_neg32q _
    obtain ⟨t, ls2, hst_tail, htpc, hreg_tail, ht12, hmem_tail, hls2, hof2⟩ :=
      ih (by omega) ls1 s' hs'pc hs'12
        (by simp [hs', symSeg4CTail.res, RegFile.get, E.eval, BinOp.eval, hw30, hdec30])
        hdigs'
        ⟨hls1.1, hls1.2.1, fun i hi => by rw [hmem2]; exact hls1.2.2 i hi⟩
        hof1
    exact ⟨t, ls2,
      Steps.of_eq ((hst1.trans hst2).trans hst_tail)
        (by simp [symSeg4CTail.res]; omega)
        (by simp [symSeg4CTail.res]; omega),
      htpc, (hreg1.trans hreg2 (by decide) (by decide)).trans hreg_tail (fun _ h => h) (fun _ h => h),
      ht12, hmem_step.trans hmem_tail, hls2, hof2⟩

shrincs_block symH0Pre := symRun {} seg4_h0_pre 0x1000#64 7
private theorem indepH0Pre : allPcIndep seg4_h0_pre = true := rfl
private theorem presH0Pre : regFilePreserved [.x5, .x6, .x7, .x11] symH0Pre.res.st.regs = true := rfl

shrincs_block symH0Loop := symRun {} seg4_h0_loop 0x1000#64 8
private theorem indepH0Loop : allPcIndep seg4_h0_loop = true := rfl
private theorem presH0Loop : regFilePreserved [.x5, .x6, .x7, .x11] symH0Loop.res.st.regs = true := rfl

private theorem smallRad_take7 : smallRad.take 7 = [8, 3, 8, 5, 3, 510, htAuth0HiRadix 0] := by decide

private theorem horner7_eq (r6 d0 d1 d2 d3 d4 d5 d6 : Nat) :
    (((((d6 * 510 + d5) * 3 + d4) * 5 + d3) * 8 + d2) * 3 + d1) * 8 + d0 =
      FracCodec.encode [8, 3, 8, 5, 3, 510, r6] [d0, d1, d2, d3, d4, d5, d6] := by
  simp only [FracCodec.encode]; ring

private theorem h0_loop_step {im : Image} {base : Word}
    (hcL : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 112))) seg4_h0_loop)
    {s : MachineState} {acc d r : Nat} {k : Nat} {x6v : Word}
    (hk : k ≤ 4) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (K4 + 112)))
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 acc)
    (hx6 : s.getReg .x6 = x6v)
    (hr : (x6v >>> ((12#64 : Word).toNat % 64) &&& 15#64) = BitVec.ofNat 64 r)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (0x1a20 + 8 * k))
    (hd : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * k)) = BitVec.ofNat 64 d) :
    ∃ t, Steps im s 8 11 t ∧
      t.pc = (if k = 0 then base + BitVec.ofNat 64 (4 * (K4 + 120))
              else base + BitVec.ofNat 64 (4 * (K4 + 112))) ∧
      t.getReg .x11 = BitVec.ofNat 64 (acc * r + d) ∧
      t.getReg .x6 = (x6v >>> ((4#64 : Word).toNat % 64)) ∧
      (k ≠ 0 → t.getReg .x7 = BitVec.ofNat 64 (0x1a20 + 8 * (k - 1))) ∧
      RegsPreserved [.x5, .x6, .x7, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  have hobl : symH0Loop.res.obligs s := by
    simp only [Result.obligs, symH0Loop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx7, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [ha]; unfold MEMORY_BYTES; omega) (by rw [ha]; omega)
  have hst := symRun_reloc symH0Loop indepH0Loop hcL s hpc hobl
  set t := symH0Loop.res.st.toState s
    (symH0Loop.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * (K4 + 112))) - 0x1000#64)) with ht
  have hx7' : BitVec.ofNat 64 (0x1a20 + 8 * k) + 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (0x1a20 + 8 * k - 8) := by
    interval_cases k <;> decide
  refine ⟨t, hst, ?_, ?_, ?_, ?_, SymState.regsPreserved presH0Loop s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [ht, SymState.toState_pc, symH0Loop.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hx14, hx7']
    by_cases h0 : k = 0
    · subst h0
      rw [if_pos rfl]
      have hult : (BitVec.ofNat 64 (0x1a20 + 8 * 0 - 8)).ult 0x1a20#64 = true := by decide
      simp only [hult, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 112))) _ _ (by decide)
    · rw [if_neg h0]
      have hult : (BitVec.ofNat 64 (0x1a20 + 8 * k - 8)).ult 0x1a20#64 = false := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (0x1a20#64 : Word).toNat = 0x1a20 from rfl,
          decide_eq_false (by omega)]
      simp only [hult, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 112))) _ _ (by decide)
  · simp only [ht, SymState.toState_getReg, symH0Loop.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hx11, hx6, hx7, BitVec.add_zero, hr, hd,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  · simp only [ht, SymState.toState_getReg, symH0Loop.res, RegFile.get, E.eval, BinOp.eval, hx6]
  · intro hne
    simp only [ht, SymState.toState_getReg, symH0Loop.res, RegFile.get, E.eval, BinOp.eval, hx7, hx7']
    congr 1; omega

theorem seg4_h0_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (hcH0 : CodeAt im (base + BitVec.ofNat 64 (4 * (K4 + 105))) seg4_h0)
    (p : ParsedSig) (henc : Encodable p)
    (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * (K4 + 105)))
    (hls : Limbs38At s ls)
    (hfit : FracCodec.ofLimbs ls * (smallRad.take 7).prod +
      FracCodec.encode (smallRad.take 7) ((smallDigits p).take 7) < 2 ^ 1216)
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hdigs : AllSmallDigsAt s p) :
    ∃ t ls', Steps im s 398 530 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31] s t ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' =
        FracCodec.ofLimbs ls * (smallRad.take 7).prod +
          FracCodec.encode (smallRad.take 7) ((smallDigits p).take 7) := by
  unfold seg4_h0 at hcH0
  obtain ⟨hcPL, hcPost⟩ := CodeAt.split hcH0 (len := 15) rfl
  obtain ⟨hcPre, hcLoop⟩ := CodeAt.split hcPL (len := 7) rfl
  unfold seg4_h0_post at hcPost
  obtain ⟨hcLi, hcCall⟩ := CodeAt.split hcPost (len := 2) rfl
  have hobl0 : symH0Pre.res.obligs s := by
    simp only [Result.obligs, symH0Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx14]
    decide
  have hst0 := symRun_reloc symH0Pre indepH0Pre hcPre s hpc hobl0
  set u0 := symH0Pre.res.st.toState s
    (symH0Pre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * (K4 + 105))) - 0x1000#64)) with hu0
  have hreg0 : RegsPreserved [.x5, .x6, .x7, .x11] s u0 := SymState.regsPreserved presH0Pre s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * (K4 + 112)) := by
    simp only [hu0, SymState.toState_pc, symH0Pre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 105))) _ _ (by decide)
  set d0 := (smallDigits p).getD 0 0
  set d1 := (smallDigits p).getD 1 0
  set d2 := (smallDigits p).getD 2 0
  set d3 := (smallDigits p).getD 3 0
  set d4 := (smallDigits p).getD 4 0
  set d5 := (smallDigits p).getD 5 0
  set d6 := (smallDigits p).getD 6 0
  have hd_mem : ∀ k < 7, u0.getMem (BitVec.ofNat 64 (0x1a20 + 8 * k)) = BitVec.ofNat 64 ((smallDigits p).getD k 0) :=
    fun k hk => by rw [hmem0]; exact hdigs k (by omega)
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 (d6 * 510 + d5) := by
    have hm6 : s.getMem (BitVec.ofNat 64 (0x1a20 + 48)) = BitVec.ofNat 64 d6 := hdigs 6 (by decide)
    have hm5 : s.getMem (BitVec.ofNat 64 (0x1a20 + 40)) = BitVec.ofNat 64 d5 := hdigs 5 (by decide)
    simp only [hu0, SymState.toState_getReg, symH0Pre.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hx14,
      show (0x1a20#64 : Word) + 48#64 = BitVec.ofNat 64 (0x1a20 + 48) from rfl,
      show (0x1a20#64 : Word) + 40#64 = BitVec.ofNat 64 (0x1a20 + 40) from rfl,
      hm6, hm5, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hu0_6 : u0.getReg .x6 = 0xffffffff83853000#64 := by
    simp [hu0, SymState.toState_getReg, symH0Pre.res, RegFile.get, E.eval]
  have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 (0x1a20 + 8 * 4) := by
    simp [hu0, SymState.toState_getReg, symH0Pre.res, RegFile.get, E.eval, BinOp.eval, hx14]
  have hu0_14 : u0.getReg .x14 = 0x1a20#64 := (hreg0 .x14 (by decide)).trans hx14
  obtain ⟨u1, hst1, hu1pc, hu1_11, hu1_6, hu1_7, hreg1, hmem1⟩ :=
    h0_loop_step hcLoop (k := 4) (r := 3) (by decide) hu0pc hu0_14 hu0_11 hu0_6 (by decide) hu0_7 (hd_mem 4 (by decide))
  rw [if_neg (by decide)] at hu1pc
  obtain ⟨u2, hst2, hu2pc, hu2_11, hu2_6, hu2_7, hreg2, hmem2⟩ :=
    h0_loop_step hcLoop (k := 3) (r := 5) (by decide) hu1pc ((hreg1 .x14 (by decide)).trans hu0_14)
      hu1_11 hu1_6 (by decide) (hu1_7 (by decide)) (by rw [hmem1]; exact hd_mem 3 (by decide))
  rw [if_neg (by decide)] at hu2pc
  obtain ⟨u3, hst3, hu3pc, hu3_11, hu3_6, hu3_7, hreg3, hmem3⟩ :=
    h0_loop_step hcLoop (k := 2) (r := 8) (by decide) hu2pc
      ((hreg2 .x14 (by decide)).trans ((hreg1 .x14 (by decide)).trans hu0_14))
      hu2_11 hu2_6 (by decide) (hu2_7 (by decide)) (by rw [hmem2, hmem1]; exact hd_mem 2 (by decide))
  rw [if_neg (by decide)] at hu3pc
  obtain ⟨u4, hst4, hu4pc, hu4_11, hu4_6, hu4_7, hreg4, hmem4⟩ :=
    h0_loop_step hcLoop (k := 1) (r := 3) (by decide) hu3pc
      ((hreg3 .x14 (by decide)).trans ((hreg2 .x14 (by decide)).trans ((hreg1 .x14 (by decide)).trans hu0_14)))
      hu3_11 hu3_6 (by decide) (hu3_7 (by decide)) (by rw [hmem3, hmem2, hmem1]; exact hd_mem 1 (by decide))
  rw [if_neg (by decide)] at hu4pc
  obtain ⟨u5, hst5, hu5pc, hu5_11, _, _, hreg5, hmem5⟩ :=
    h0_loop_step hcLoop (k := 0) (r := 8) (by decide) hu4pc
      ((hreg4 .x14 (by decide)).trans ((hreg3 .x14 (by decide)).trans ((hreg2 .x14 (by decide)).trans ((hreg1 .x14 (by decide)).trans hu0_14))))
      hu4_11 hu4_6 (by decide) (hu4_7 (by decide)) (by rw [hmem4, hmem3, hmem2, hmem1]; exact hd_mem 0 (by decide))
  rw [if_pos rfl] at hu5pc
  have htake7 : (smallDigits p).take 7 = [d0, d1, d2, d3, d4, d5, d6] := by
    apply List.ext_getElem
    · simp [List.length_take, smallDigits_len]
    · intro i hi1 _
      have hi7 : i < 7 := by simp only [List.length_take, smallDigits_len] at hi1; omega
      rw [List.getElem_take]
      interval_cases i <;>
        exact (List.getD_eq_getElem (smallDigits p) 0 (by rw [smallDigits_len]; omega)).symm
  have hu5_enc : u5.getReg .x11 = BitVec.ofNat 64 (FracCodec.encode (smallRad.take 7) ((smallDigits p).take 7)) := by
    rw [hu5_11, smallRad_take7, htake7, horner7_eq]
  have hst6 := step_li31 (rd := 10#5) (by decide) h0_prod_lt hcLi u5 hu5pc
  set u6 := (u5.setReg .x10 (BitVec.ofNat 64 (smallRad.take 7).prod)).setPC
    (base + BitVec.ofNat 64 (4 * (K4 + 120)) + 8#64) with hu6
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * (K4 + 122)) := by
    rw [hu6]; change base + BitVec.ofNat 64 (4 * (K4 + 120)) + 8#64 = _
    rw [show (8#64 : Word) = BitVec.ofNat 64 (4 * 2) from rfl, pc_add_off]
  have hst70 := step_callAt (cur := K4 + 122) (tgt := IDX_MULABS) (by decide) (.inl (by decide)) hcCall u6 hu6pc
  have hst7 : Steps im u6 1 1 ((u6.setReg .x31 (base + BitVec.ofNat 64 (4 * IDX_SEG5))).setPC
      (base - BitVec.ofNat 64 (4 * 4611686018427386630))) := by
    rw [BitVec.sub_eq_add_neg,
      show (-(BitVec.ofNat 64 (4 * 4611686018427386630)) : Word) = BitVec.ofNat 64 (4 * IDX_MULABS) from by decide]
    exact hst70
  set u7 := (u6.setReg .x31 (base + BitVec.ofNat 64 (4 * IDX_SEG5))).setPC
    (base - BitVec.ofNat 64 (4 * 4611686018427386630)) with hu7
  have hmem_u7 : ∀ a, u7.getMem a = s.getMem a := fun a => by
    rw [hu7, MachineState.getMem_setPC, MachineState.getMem_setReg,
      hu6, MachineState.getMem_setPC, MachineState.getMem_setReg,
      hmem5, hmem4, hmem3, hmem2, hmem1, hmem0]
  have hreg_u7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31] s u7 :=
    (((((((((hreg0.mono (by decide)).trans (hreg1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      ((setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31]) (by decide) u5 _).trans
        (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)).trans
      ((setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31]) (by decide) u6 _).trans
        (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)))
  have henc_lt : FracCodec.encode (smallRad.take 7) ((smallDigits p).take 7) < 2 ^ 32 :=
    lt_trans (FracCodec.encode_lt (valid_take (smallDigits_valid henc) 7)) (by have := h0_prod_lt; omega)
  obtain ⟨t, ls', hst8, htpc, hreg8, hmem8, hls', hof'⟩ :=
    muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u7 rfl ls
      ⟨hls.1, hls.2.1, fun i hi => by rw [hmem_u7]; exact hls.2.2 i hi⟩
      (smallRad.take 7).prod (FracCodec.encode (smallRad.take 7) ((smallDigits p).take 7))
      (by have := h0_prod_lt; omega) henc_lt hfit
      (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)])
      (by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu5_enc])
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5) := by
    rw [htpc, hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hcCall (by decide) IDX_SEG5 (by decide)
  refine ⟨t, ls',
    Steps.of_eq ((((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hst8)
      (by simp [symH0Pre.res]) (by simp [symH0Pre.res]),
    htpc', hreg_u7.trans hreg8 (fun _ h => h) (by decide),
    fun a ha => (hmem8 a ha).trans (hmem_u7 a), hls', hof'⟩

theorem stage4_run {im : Image} {base : Word}
    (hc4 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4)) seg4) (hlp : HelpersAt im base)
    (h61 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_QUAD61)) quad61Code)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4))
    (p : ParsedSig) (henc : Encodable p)
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hdigs : AllSmallDigsAt s p) :
    ∃ t ls, Steps im s 16749 22557 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p) := by
  unfold seg4 at hc4
  have hh1_len : seg4_h1.length = 3 := rfl
  have hc_len : seg4_chains.length = 5 := rfl
  have hz_len : seg4_zero.length = 7 := rfl
  obtain ⟨h4, hcH0⟩ := CodeAt.split hc4 (len := 36) (by
    simp only [List.length_append, hz_len, pathQuadsCode_len, hc_len, hh1_len])
  obtain ⟨h3, hcH1⟩ := CodeAt.split h4 (len := 33) (by
    simp only [List.length_append, hz_len, pathQuadsCode_len, hc_len])
  obtain ⟨h2, hcCh⟩ := CodeAt.split h3 (len := 28) (by
    simp only [List.length_append, hz_len, pathQuadsCode_len])
  obtain ⟨hcZ, hcPQ⟩ := CodeAt.split h2 (len := 7) hz_len
  obtain ⟨u1, hst1, hu1pc, hreg1, hmem1, hls1⟩ := stage4_zero_run hcZ s hpc
  have hdigs1 : AllSmallDigsAt u1 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem1 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
    exact hdigs k hk
  obtain ⟨u2, ls2, hst2, hu2pc, hreg2, hu2_12, hmem2, hls2, hof2⟩ :=
    pathQuads_run hlp h61 p henc (List.replicate 38 0) u1 hcPQ hu1pc
      (by rw [hreg1 .x14 (by decide), hx14]) hdigs1 hls1 (by decide)
  have hdigs2 : AllSmallDigsAt u2 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem2 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
    exact hdigs1 k hk
  unfold seg4_chains at hcCh
  obtain ⟨hch2, hcCTail⟩ := CodeAt.split hcCh (len := 3) rfl
  obtain ⟨hcCInit, hcCQ⟩ := CodeAt.split hch2 (len := 1) rfl
  have hst3a := symRun_reloc symSeg4CInit indepSeg4CInit hcCInit u2 hu2pc
    (by simp [Result.obligs, symSeg4CInit.res, Oblig.all])
  set u2' := symSeg4CInit.res.st.toState u2
    (symSeg4CInit.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * (K4 + 97))) - 0x1000#64)) with hu2'
  have hreg3a : RegsPreserved [.x30] u2 u2' := SymState.regsPreserved presSeg4CInit u2 _
  have hmem3a : ∀ a, u2'.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu2'pc : u2'.pc = base + BitVec.ofNat 64 (4 * (K4 + 98)) := by
    simp only [hu2', SymState.toState_pc, symSeg4CInit.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (K4 + 97))) _ _ (by decide)
  have hu2_14 : u2.getReg .x14 = 0x1a20#64 := by
    rw [hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14]
  obtain ⟨u3, ls3, hst3b, hu3pc, hreg3b, hu3_12, hmem3b, hls3, hof3⟩ :=
    stage4_chains_loop_run hcCQ hcCTail hlp h61 p henc 32 (by decide) ls2 u2' hu2'pc
      ((hreg3a .x12 (by decide)).trans hu2_12)
      (by simp [hu2', symSeg4CInit.res, RegFile.get, E.eval])
      (fun k hk => by rw [hmem3a]; exact hdigs2 k hk)
      ⟨hls2.1, hls2.2.1, fun i hi => by rw [hmem3a]; exact hls2.2.2 i hi⟩
      hof2
  have hdigs3 : AllSmallDigsAt u3 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem3b _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega), hmem3a]
    exact hdigs2 k hk
  have hu3_14 : u3.getReg .x14 = 0x1a20#64 := by
    rw [hreg3b .x14 (by decide), hreg3a .x14 (by decide), hu2_14]
  have hds1_len : (((smallDigits p).drop 7).take 4).length = 4 := by
    simp [List.length_take, List.length_drop, smallDigits_len]
  have hsp1 := encode_drop_split p 7 4 (by decide)
  obtain ⟨u4, ls4, hst4, hu4pc, hreg4, _, hmem4, hls4, hof4⟩ :=
    quadGroup_run hlp 7 (quadPackAt 7) (K4 + 102) h1_facts ⟨by omega, by omega⟩ _ hds1_len
      (valid_take (valid_drop (smallDigits_valid henc) 7) 4)
      hcH1 ls3 u3 hu3pc hls3
      (by rw [hof3, ← hsp1]; exact lt_trans (encode_drop_lt henc 7) pow_small_lt_1216)
      hu3_12
      (fun j hj => by
        rw [hdigs3 (7 + j) (by omega)]
        apply congrArg (BitVec.ofNat 64)
        rw [List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega),
          List.getD_eq_getElem _ _ (by omega), List.getElem_take, List.getElem_drop])
  have hof4' : FracCodec.ofLimbs ls4 = FracCodec.encode (smallRad.drop 7) ((smallDigits p).drop 7) := by
    rw [hof4, hof3, ← hsp1]
  have hdigs4 : AllSmallDigsAt u4 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem4 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
    exact hdigs3 k hk
  have hsp0 := encode_drop_split p 0 7 (by decide)
  simp only [List.drop_zero, Nat.zero_add] at hsp0
  obtain ⟨t, ls5, hst5, htpc, hreg5, hmem5, hls5, hof5⟩ :=
    seg4_h0_run hlp hcH0 p henc ls4 u4 hu4pc hls4
      (by rw [hof4', ← hsp0]
          have := encode_drop_lt henc 0
          simp only [List.drop_zero] at this
          exact lt_trans this pow_small_lt_1216)
      (by rw [hreg4 .x14 (by decide), hu3_14]) hdigs4
  have hmem3 : MemEqOutside [(0x1800, 0x1930)] u2 u3 := fun a ha => (hmem3b a ha).trans (hmem3a a)
  refine ⟨t, ls5,
    Steps.of_eq (((((hst1.trans hst2).trans hst3a).trans hst3b).trans hst4).trans hst5)
      (by simp [symSeg4CInit.res])
      (by simp [symSeg4CInit.res]),
    htpc,
    ((((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3a (fun _ h => h) (by decide)).trans
      hreg3b (fun _ h => h) (fun _ h => h)).trans hreg4 (fun _ h => h) (by decide)).trans
      hreg5 (fun _ h => h) (by decide),
    (((hmem1.trans hmem2).trans hmem3).trans hmem4).trans hmem5,
    hls5, by rw [hof5, hof4', ← hsp0]⟩

theorem ofLimbs_append (a b : List Nat) :
    FracCodec.ofLimbs (a ++ b) = FracCodec.ofLimbs a + 2 ^ (32 * a.length) * FracCodec.ofLimbs b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, FracCodec.ofLimbs_cons, List.length_cons, ih, Nat.mul_succ, pow_add]
    ring

shrincs_block symSeg5Init := symRun {} seg5_init 0x1000#64 8
private theorem indepSeg5Init : allPcIndep seg5_init = true := rfl
private theorem presSeg5Init : regFilePreserved [.x12, .x13] symSeg5Init.res.st.regs = true := rfl

shrincs_block symSeg5Loop := symRun {} seg5_loop 0x1000#64 20
private theorem indepSeg5Loop : allPcIndep seg5_loop = true := rfl
private theorem presSeg5Loop : regFilePreserved [.x5, .x6, .x10, .x12, .x15, .x16] symSeg5Loop.res.st.regs = true := rfl

shrincs_block symSeg5Last := symRun {} seg5_last 0x1000#64 10
private theorem indepSeg5Last : allPcIndep seg5_last = true := rfl
private theorem presSeg5Last : regFilePreserved [.x6, .x11, .x12] symSeg5Last.res.st.regs = true := rfl

shrincs_block symSeg5Flush := symRun {} seg5_flush 0x1000#64 4
private theorem indepSeg5Flush : allPcIndep seg5_flush = true := rfl
private theorem presSeg5Flush : regFilePreserved [] symSeg5Flush.res.st.regs = true := rfl

theorem decode_ret_ra : decodeInstruction W_RET_RA = some (.base (.JALR .x0 .x1 0#12)) := rfl

theorem step_ret_ra {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_RET_RA]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [hc.fetch s hpc, decode_ret_ra]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem stage5_loop_run {im : Image} {base : Word}
    (hcLoop : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_S5L)) seg5_loop)
    (ls : List Nat) (N0 : Nat) :
    ∀ (rem idx : Nat) (_hsum : idx + (rem + 1) = 18) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * IDX_S5L) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1800 + 16 * idx) →
      s.getReg .x13 = 0x1920#64 →
      Limbs38At s ls →
      BitBuf s (OFF_SMALL + 64 * idx) (N0 + FracCodec.ofLimbs (ls.take (2 * idx)) * 2 ^ OFF_SMALL) →
      ∃ t, Steps im s (13 * (rem + 1)) (13 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * IDX_S5J) ∧
        RegsPreserved [.x5, .x6, .x10, .x12, .x15, .x16] s t ∧
        t.getReg .x12 = 0x1920#64 ∧
        MemEqOutside [(80, 80 + S_BYTES)] s t ∧
        BitBuf t (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum s hpc hx12 hx13 hls hbuf
    have hidx : idx = 17 := by omega
    subst hidx
    have hwc := wire_consts
    set P := OFF_SMALL + 64 * 17
    set N := N0 + FracCodec.ofLimbs (ls.take 34) * 2 ^ OFF_SMALL
    have hP_val : P = 21917 := by simp only [P]; omega
    have hptr : (BitVec.ofNat 64 (80 + 8 * (P / 64))).toNat = 80 + 8 * (P / 64) := bv_ofNat_toNat_of_lt (by omega)
    have hl0a : (BitVec.ofNat 64 (0x1800 + 16 * 17)).toNat = 0x1800 + 16 * 17 := by decide
    have hl1a : (BitVec.ofNat 64 (0x1800 + 16 * 17) + 8#64).toNat = 0x1800 + 16 * 17 + 8 := by decide
    have hobl : symSeg5Loop.res.obligs s := by
      simp only [Result.obligs, symSeg5Loop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx12, hbuf.dst, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hptr]; unfold MEMORY_BYTES; omega) (by rw [hptr]; omega),
        accessValid_of_nat _ 8 (by rw [hl1a]; unfold MEMORY_BYTES; omega) (by rw [hl1a]),
        accessValid_of_nat _ 8 (by rw [hl0a]; unfold MEMORY_BYTES; omega) (by rw [hl0a])⟩
    have hst := symRun_reloc symSeg5Loop indepSeg5Loop hcLoop s hpc hobl
    set t := symSeg5Loop.res.st.toState s
      (symSeg5Loop.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_S5L)) - 0x1000#64)) with ht
    set l0 := ls.getD 34 0
    set l1 := ls.getD 35 0
    have hl0_lt : l0 < 2 ^ 32 := by
      rw [show l0 = ls[34]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]
      exact hls.2.1 _ (List.getElem_mem _)
    have hl1_lt : l1 < 2 ^ 32 := by
      rw [show l1 = ls[35]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]
      exact hls.2.1 _ (List.getElem_mem _)
    have hm0 : s.getMem (BitVec.ofNat 64 (0x1800 + 16 * 17)) = BitVec.ofNat 64 l0 := hls.2.2 34 (by decide)
    have hm1 : s.getMem (BitVec.ofNat 64 (0x1800 + 16 * 17) + 8#64) = BitVec.ofNat 64 l1 := hls.2.2 35 (by decide)
    set v : Word := BitVec.ofNat 64 (l0 + l1 * 2 ^ 32)
    have hv_eq : BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< ((32#64 : Word).toNat % 64)) = v := by
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl]
      exact bv_or_shift_eq_add hl0_lt (by decide) (by
        have hmul : l1 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hl1_lt (by decide)
        have h64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
        omega)
    have hv_toNat : v.toNat = l0 + l1 * 2 ^ 32 := bv_ofNat_toNat_of_lt (by
      have hmul : l1 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hl1_lt (by decide)
      have h64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega)
    have hP64 : P + 64 = OFF_SMALL + 1152 := rfl
    have hN_eq : N + v.toNat * 2 ^ P = N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL := by
      have htake : ls.take 36 = ls.take 34 ++ [l0, l1] := by
        apply List.ext_getElem
        · simp [List.length_take, hls.1]
        · intro i hi1 hi2
          have hi36 : i < 36 := by simp [List.length_take, hls.1] at hi1; exact hi1
          by_cases h34 : i < 34
          · rw [List.getElem_append_left (by simp [List.length_take, hls.1]; omega),
              List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by simp [List.length_take, hls.1]; omega)]
            have hlen34 : (ls.take 34).length = 34 := by simp [List.length_take, hls.1]
            interval_cases i
            · simp only [hlen34, Nat.sub_self, List.getElem_cons_zero, l0, List.getElem_take]
              exact (List.getD_eq_getElem _ _ (by rw [hls.1]; decide)).symm
            · simp only [hlen34, show 35 - 34 = 1 from rfl, List.getElem_cons_succ,
                List.getElem_cons_zero, l1, List.getElem_take]
              exact (List.getD_eq_getElem _ _ (by rw [hls.1]; decide)).symm
      rw [htake, ofLimbs_append, show (ls.take 34).length = 34 by simp [List.length_take, hls.1],
        hv_toNat, show 32 * 34 = 64 * 17 by decide]
      simp only [FracCodec.ofLimbs, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_comm (2 ^ 32) l1, Nat.mul_comm (2 ^ (64 * 17)) _]
      exact nat_append_pow_eq N0 (FracCodec.ofLimbs (ls.take 34)) (l0 + l1 * 2 ^ 32) OFF_SMALL (64 * 17)
    have hmem_out : MemEqOutside [(80, 80 + S_BYTES)] s t := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (80, 80 + S_BYTES) (by simp)
      simp only [symSeg5Loop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hbuf.dst, BitVec.add_zero, hptr] at this; omega
    have hbuf_t : BitBuf t (P + 64) (N + v.toNat * 2 ^ P) := by
      have hbc : P % 64 < 64 := Nat.mod_lt _ (by decide)
      have hbc_toNat : (BitVec.ofNat 64 (P % 64)).toNat = P % 64 := bv_ofNat_toNat_of_lt (by omega)
      have hv_ofNat : BitVec.ofNat 64 v.toNat = v := by simp
      refine ⟨append_lt hbuf.lt v.isLt, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [ht, SymState.toState_getReg, symSeg5Loop.res, RegFile.get, E.eval, BinOp.eval,
          hbuf.dst, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        apply congrArg (BitVec.ofNat 64); omega
      · simp only [ht, SymState.toState_getReg, symSeg5Loop.res, RegFile.get, E.eval, BinOp.eval,
          UnOp.eval, LoadKind.fromWord, hx12, hbuf.bc, BitVec.add_zero, hm0, hm1, hv_eq,
          show (1#64 : Word).toNat % 64 = 1 from rfl, bv_xori_neg1_mod64 (P % 64) hbc]
        rw [show (P + 64) / 64 = P / 64 + 1 by omega, acc_next_append hbuf.lt]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          ← pow_add, show 1 + (63 - P % 64) = 64 - P % 64 by omega,
          bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]
      · rw [SymState.regsPreserved presSeg5Loop s _ .x17 (by decide), hbuf.bc]
        apply congrArg (BitVec.ofNat 64); omega
      · intro j hj
        have hPdiv : (P + 64) / 64 = P / 64 + 1 := by omega
        rw [hPdiv] at hj
        by_cases hjeq : j = P / 64
        · subst hjeq
          simp only [ht, SymState.toState_getMem, symSeg5Loop.res, memEval, Addr.eval, E.eval,
            BinOp.eval, UnOp.eval, LoadKind.fromWord, hx12, hbuf.dst, hbuf.acc, hbuf.bc,
            BitVec.add_zero, ↓reduceIte, hm0, hm1, hv_eq, hbc_toNat, Nat.mod_eq_of_lt hbc]
          simpa [hv_ofNat] using word_cur_append hbuf.lt v.isLt
        · have hjlt : j < P / 64 := by omega
          have hne : BitVec.ofNat 64 (80 + 8 * j) ≠ BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), hptr] at this; omega
          simp only [ht, SymState.toState_getMem, symSeg5Loop.res, memEval, Addr.eval, E.eval,
            hbuf.dst, BitVec.add_zero, if_neg hne]
          rw [hbuf.words j hjlt, word_below_append hjlt]
    rw [hP64, hN_eq] at hbuf_t
    refine ⟨t, Steps.of_eq hst (by simp [symSeg5Loop.res]) (by simp [symSeg5Loop.res]),
      by simp only [ht, SymState.toState_pc, symSeg5Loop.res, E.eval, BinOp.eval, CmpOp.eval, hx12, hx13]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_S5L)) _ _ (by decide),
      SymState.regsPreserved presSeg5Loop s _,
      by simp [ht, symSeg5Loop.res, RegFile.get, E.eval, BinOp.eval, hx12],
      hmem_out, hbuf_t⟩
  | succ rem' ih =>
    intro idx hsum s hpc hx12 hx13 hls hbuf
    have hwc := wire_consts
    have hidx_lt : idx < 17 := by omega
    set P := OFF_SMALL + 64 * idx
    set N := N0 + FracCodec.ofLimbs (ls.take (2 * idx)) * 2 ^ OFF_SMALL
    have hptr : (BitVec.ofNat 64 (80 + 8 * (P / 64))).toNat = 80 + 8 * (P / 64) :=
      bv_ofNat_toNat_of_lt (by simp only [P]; omega)
    have hl0a : (BitVec.ofNat 64 (0x1800 + 16 * idx)).toNat = 0x1800 + 16 * idx :=
      bv_ofNat_toNat_of_lt (by omega)
    have hl1a : (BitVec.ofNat 64 (0x1800 + 16 * idx) + 8#64).toNat = 0x1800 + 16 * idx + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
    have hobl : symSeg5Loop.res.obligs s := by
      simp only [Result.obligs, symSeg5Loop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx12, hbuf.dst, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hptr]; unfold MEMORY_BYTES; simp only [P]; omega) (by rw [hptr]; omega),
        accessValid_of_nat _ 8 (by rw [hl1a]; unfold MEMORY_BYTES; omega) (by rw [hl1a]; omega),
        accessValid_of_nat _ 8 (by rw [hl0a]; unfold MEMORY_BYTES; omega) (by rw [hl0a]; omega)⟩
    have hst1 := symRun_reloc symSeg5Loop indepSeg5Loop hcLoop s hpc hobl
    set u := symSeg5Loop.res.st.toState s
      (symSeg5Loop.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_S5L)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x5, .x6, .x10, .x12, .x15, .x16] s u := SymState.regsPreserved presSeg5Loop s _
    have hmem1 : MemEqOutside [(80, 80 + S_BYTES)] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (80, 80 + S_BYTES) (by simp)
      simp only [symSeg5Loop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hbuf.dst, BitVec.add_zero, hptr] at this; simp only [P] at this; omega
    set l0 := ls.getD (2 * idx) 0
    set l1 := ls.getD (2 * idx + 1) 0
    have hl0_lt : l0 < 2 ^ 32 := by
      rw [show l0 = ls[2 * idx]'(by rw [hls.1]; omega) from List.getD_eq_getElem _ _ (by rw [hls.1]; omega)]
      exact hls.2.1 _ (List.getElem_mem _)
    have hl1_lt : l1 < 2 ^ 32 := by
      rw [show l1 = ls[2 * idx + 1]'(by rw [hls.1]; omega) from List.getD_eq_getElem _ _ (by rw [hls.1]; omega)]
      exact hls.2.1 _ (List.getElem_mem _)
    have hm0 : s.getMem (BitVec.ofNat 64 (0x1800 + 16 * idx)) = BitVec.ofNat 64 l0 := by
      have := hls.2.2 (2 * idx) (by omega)
      rwa [show 0x1800 + 8 * (2 * idx) = 0x1800 + 16 * idx by omega] at this
    have hm1 : s.getMem (BitVec.ofNat 64 (0x1800 + 16 * idx) + 8#64) = BitVec.ofNat 64 l1 := by
      have := hls.2.2 (2 * idx + 1) (by omega)
      rw [show BitVec.ofNat 64 (0x1800 + 16 * idx) + 8#64 = BitVec.ofNat 64 (0x1800 + 8 * (2 * idx + 1)) from by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1; omega]
      exact this
    set v : Word := BitVec.ofNat 64 (l0 + l1 * 2 ^ 32)
    have hv_eq : BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< ((32#64 : Word).toNat % 64)) = v := by
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl]
      exact bv_or_shift_eq_add hl0_lt (by decide) (by
        have hmul : l1 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hl1_lt (by decide)
        have h64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
        omega)
    have hv_toNat : v.toNat = l0 + l1 * 2 ^ 32 := bv_ofNat_toNat_of_lt (by
      have hmul : l1 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hl1_lt (by decide)
      have h64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega)
    have hP64 : P + 64 = OFF_SMALL + 64 * (idx + 1) := by simp only [P]; omega
    have hN_eq : N + v.toNat * 2 ^ P = N0 + FracCodec.ofLimbs (ls.take (2 * (idx + 1))) * 2 ^ OFF_SMALL := by
      have htake : ls.take (2 * (idx + 1)) = ls.take (2 * idx) ++ [l0, l1] := by
        apply List.ext_getElem
        · simp [List.length_take, hls.1]; omega
        · intro i hi1 hi2
          have hi_lt : i < 2 * (idx + 1) := by simp [List.length_take, hls.1] at hi1; omega
          by_cases hlt : i < 2 * idx
          · rw [List.getElem_append_left (by simp [List.length_take, hls.1]; omega),
              List.getElem_take, List.getElem_take]
          · rw [List.getElem_append_right (by simp [List.length_take, hls.1]; omega)]
            have hlen_i : (ls.take (2 * idx)).length = 2 * idx := by simp [List.length_take, hls.1]; omega
            rcases (show i = 2 * idx ∨ i = 2 * idx + 1 by omega) with rfl | rfl
            · simp only [hlen_i, Nat.sub_self, List.getElem_cons_zero, l0, List.getElem_take]
              exact (List.getD_eq_getElem _ _ (by rw [hls.1]; omega)).symm
            · simp only [hlen_i, show 2 * idx + 1 - 2 * idx = 1 by omega, List.getElem_cons_succ,
                List.getElem_cons_zero, l1, List.getElem_take]
              exact (List.getD_eq_getElem _ _ (by rw [hls.1]; omega)).symm
      rw [htake, ofLimbs_append, show (ls.take (2 * idx)).length = 2 * idx by simp [List.length_take, hls.1]; omega,
        hv_toNat, show 32 * (2 * idx) = 64 * idx by omega]
      simp only [FracCodec.ofLimbs, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_comm (2 ^ 32) l1, Nat.mul_comm (2 ^ (64 * idx)) _]
      exact nat_append_pow_eq N0 (FracCodec.ofLimbs (ls.take (2 * idx))) (l0 + l1 * 2 ^ 32) OFF_SMALL (64 * idx)
    have hbuf_u : BitBuf u (P + 64) (N + v.toNat * 2 ^ P) := by
      have hbc : P % 64 < 64 := Nat.mod_lt _ (by decide)
      have hbc_toNat : (BitVec.ofNat 64 (P % 64)).toNat = P % 64 := bv_ofNat_toNat_of_lt (by omega)
      have hv_ofNat : BitVec.ofNat 64 v.toNat = v := by simp
      refine ⟨append_lt hbuf.lt v.isLt, by simp only [P]; omega, ?_, ?_, ?_, ?_⟩
      · simp only [hu, SymState.toState_getReg, symSeg5Loop.res, RegFile.get, E.eval, BinOp.eval,
          hbuf.dst, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        apply congrArg (BitVec.ofNat 64); omega
      · simp only [hu, SymState.toState_getReg, symSeg5Loop.res, RegFile.get, E.eval, BinOp.eval,
          UnOp.eval, LoadKind.fromWord, hx12, hbuf.bc, BitVec.add_zero, hm0, hm1, hv_eq,
          show (1#64 : Word).toNat % 64 = 1 from rfl, bv_xori_neg1_mod64 (P % 64) hbc]
        rw [show (P + 64) / 64 = P / 64 + 1 by omega, acc_next_append hbuf.lt]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          ← pow_add, show 1 + (63 - P % 64) = 64 - P % 64 by omega,
          bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]
      · rw [hreg1 .x17 (by decide), hbuf.bc]
        apply congrArg (BitVec.ofNat 64); omega
      · intro j hj
        have hPdiv : (P + 64) / 64 = P / 64 + 1 := by omega
        rw [hPdiv] at hj
        by_cases hjeq : j = P / 64
        · subst hjeq
          simp only [hu, SymState.toState_getMem, symSeg5Loop.res, memEval, Addr.eval, E.eval,
            BinOp.eval, UnOp.eval, LoadKind.fromWord, hx12, hbuf.dst, hbuf.acc, hbuf.bc,
            BitVec.add_zero, ↓reduceIte, hm0, hm1, hv_eq, hbc_toNat, Nat.mod_eq_of_lt hbc]
          simpa [hv_ofNat] using word_cur_append hbuf.lt v.isLt
        · have hjlt : j < P / 64 := by omega
          have hne : BitVec.ofNat 64 (80 + 8 * j) ≠ BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by simp only [P] at hjlt; omega), hptr] at this; omega
          simp only [hu, SymState.toState_getMem, symSeg5Loop.res, memEval, Addr.eval, E.eval,
            hbuf.dst, BitVec.add_zero, if_neg hne]
          rw [hbuf.words j hjlt, word_below_append hjlt]
    rw [hP64, hN_eq] at hbuf_u
    have hadd16 : BitVec.ofNat 64 (0x1800 + 16 * idx) + 16#64 = BitVec.ofNat 64 (0x1800 + 16 * (idx + 1)) := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (0x1800 + 16 * (idx + 1))).ult 0x1920#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (0x1920#64 : Word).toNat = 0x1920 from rfl,
        decide_eq_true (by omega)]
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * IDX_S5L) := by
      simp only [hu, SymState.toState_pc, symSeg5Loop.res, E.eval, BinOp.eval, CmpOp.eval,
        hx12, hx13, hadd16, hultT, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_S5L)) 0x1000#64 (BitVec.ofNat 64 (4 * IDX_S5L)) (by decide)
    have hls_u : Limbs38At u ls := ⟨hls.1, hls.2.1, fun i hi => by
      have ha : (BitVec.ofNat 64 (0x1800 + 8 * i)).toNat = 0x1800 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
      rw [hmem1 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
      exact hls.2.2 i hi⟩
    obtain ⟨t, hst2, htpc, hreg2, ht12, hmem2, hbuf2⟩ :=
      ih (idx + 1) (by omega) u hupc
        (by simp [hu, symSeg5Loop.res, RegFile.get, E.eval, BinOp.eval, hx12, hadd16])
        (by rw [hreg1 .x13 (by decide), hx13]) hls_u hbuf_u
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [symSeg5Loop.res]; omega)
        (by simp [symSeg5Loop.res]; omega),
      htpc, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ht12, hmem1.trans hmem2, hbuf2⟩

theorem readBuffer_of_words {t : MachineState} {p : ParsedSig} {N : Nat}
    (hwords : ∀ j < 345, t.getMem (BitVec.ofNat 64 (80 + 8 * j)) = BitVec.ofNat 64 (N / 2 ^ (64 * j)))
    (hbits : ∀ k < 8 * S_BYTES, N.testBit k = (encodeSig p).getLsbD k) :
    readBuffer t 80 S_BYTES = encodeSig p := by
  have hwc := wire_consts
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi]
  set wIdx := i / 64
  set bIdx := (i / 8) % 8
  set bitIdx := i % 8
  have hwIdx : wIdx < 345 := by omega
  have hbIdx : bIdx < 8 := Nat.mod_lt _ (by decide)
  have hbitIdx : bitIdx < 8 := Nat.mod_lt _ (by decide)
  have hgb := getByte_aligned_eq t 80#64 (by decide) wIdx bIdx hbIdx
    (by rw [show (80#64 : Word).toNat = 80 from rfl]; omega)
  have haddr : 80 + i / 8 = (80#64 : Word).toNat + (8 * wIdx + bIdx) := by
    rw [show (80#64 : Word).toNat = 80 from rfl]; omega
  rw [haddr, hgb, show (80#64 : Word) + BitVec.ofNat 64 (8 * wIdx) = BitVec.ofNat 64 (80 + 8 * wIdx) from by
    rw [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_add],
    hwords wIdx hwIdx, extractByte_getLsbD, decide_eq_true hbitIdx, Bool.true_and,
    BitVec.getLsbD_ofNat, decide_eq_true (by omega : bIdx * 8 + bitIdx < 64), Bool.true_and,
    Nat.testBit_div_two_pow, show bIdx * 8 + bitIdx + 64 * wIdx = i by omega]
  exact hbits i hi

theorem stage5_body_run {im : Image} {base : Word}
    (hc5a : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_S5I)) seg5a)
    (hc5b : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_S5T)) seg5b) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_S5I))
    (p : ParsedSig) (henc : Encodable p)
    (ls : List Nat) (hls : Limbs38At s ls)
    (hof : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p))
    (N0 : Nat) (hbuf : BitBuf s OFF_SMALL N0)
    (hbits : ∀ k < OFF_SMALL, N0.testBit k = (encodeSig p).getLsbD k) :
    ∃ t k, k ≤ 259 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved leafClob s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      readBuffer t 80 S_BYTES = encodeSig p := by
  have hwc := wire_consts
  unfold seg5a at hc5a
  unfold seg5b at hc5b
  obtain ⟨h2, hcJ⟩ := CodeAt.split hc5a (len := 17) rfl
  obtain ⟨hcInit, hcLoop⟩ := CodeAt.split h2 (len := 4) rfl
  obtain ⟨h5, hcRet⟩ := CodeAt.split hc5b (len := 7) rfl
  obtain ⟨h4, hcFlush⟩ := CodeAt.split h5 (len := 6) rfl
  obtain ⟨hcLast, hcCall⟩ := CodeAt.split h4 (len := 5) rfl
  have hst1 := symRun_reloc symSeg5Init indepSeg5Init hcInit s hpc
    (by simp [Result.obligs, symSeg5Init.res, Oblig.all])
  set u1 := symSeg5Init.res.st.toState s
    (symSeg5Init.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_S5I)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x12, .x13] s u1 := SymState.regsPreserved presSeg5Init s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * IDX_S5L) := by
    simp only [hu1, SymState.toState_pc, symSeg5Init.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_S5I)) _ _ (by decide)
  obtain ⟨u2r, hst2r, hu2rpc, hreg2r, hu2r_12, hmem2r, hbuf2r⟩ :=
    stage5_loop_run hcLoop ls N0 17 0 rfl u1 hu1pc
      (by simp [hu1, symSeg5Init.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu1, symSeg5Init.res, RegFile.get, E.eval, BinOp.eval])
      ⟨hls.1, hls.2.1, fun i hi => by rw [hmem1]; exact hls.2.2 i hi⟩
      (by
        simpa using hbuf.of_frame (rs := []) (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide))
          (hreg1 .x17 (by decide)) (fun a _ => hmem1 a) (fun _ h => by cases h))
  -- Yukon X4b: from the first piece to the second
  have hcJ' : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_S5J)) [jumpAt IDX_S5J IDX_S5T] := hcJ
  have hstJ := step_jumpAt (cur := IDX_S5J) (tgt := IDX_S5T) (by decide) (.inl (by decide)) hcJ' u2r hu2rpc
  set u2 := u2r.setPC (base + BitVec.ofNat 64 (4 * IDX_S5T)) with hu2
  have hst2 : Steps im u1 (13 * (17 + 1) + 1) (13 * (17 + 1) + 1) u2 := hst2r.trans hstJ
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * IDX_S5T) := rfl
  have hreg2 : RegsPreserved [.x5, .x6, .x10, .x12, .x15, .x16] u1 u2 := fun r hr =>
    MachineState.getReg_setPC.trans (hreg2r r hr)
  have hu2_12 : u2.getReg .x12 = 0x1920#64 := MachineState.getReg_setPC.trans hu2r_12
  have hmem2 : MemEqOutside [(80, 80 + S_BYTES)] u1 u2 := fun a ha =>
    MachineState.getMem_setPC.trans (hmem2r a ha)
  have hbuf2 : BitBuf u2 (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) :=
    hbuf2r.of_frame (rs := []) MachineState.getReg_setPC MachineState.getReg_setPC MachineState.getReg_setPC
      (fun _ _ => MachineState.getMem_setPC) (fun _ h => by cases h)
  have hobl3 : symSeg5Last.res.obligs u2 := by
    simp only [Result.obligs, symSeg5Last.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu2_12, BitVec.add_zero, and_true]
    exact ⟨by decide, by decide⟩
  have hst3 := symRun_reloc symSeg5Last indepSeg5Last hcLast u2 hu2pc hobl3
  set u3 := symSeg5Last.res.st.toState u2
    (symSeg5Last.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * IDX_S5T)) - 0x1000#64)) with hu3
  have hreg3 : RegsPreserved [.x6, .x11, .x12] u2 u3 := SymState.regsPreserved presSeg5Last u2 _
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * IDX_S5V) := by
    simp only [hu3, SymState.toState_pc, symSeg5Last.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_S5T)) _ _ (by decide)
  set l36 := ls.getD 36 0
  set l37 := ls.getD 37 0
  have hl36_lt : l36 < 2 ^ 32 := by
    rw [show l36 = ls[36]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]
    exact hls.2.1 _ (List.getElem_mem _)
  have hl37_lt : l37 < 2 ^ 32 := by
    rw [show l37 = ls[37]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]
    exact hls.2.1 _ (List.getElem_mem _)
  have hls_split : FracCodec.ofLimbs ls = FracCodec.ofLimbs (ls.take 36) + 2 ^ 1152 * (l36 + l37 * 2 ^ 32) := by
    have hfull : ls = ls.take 36 ++ [l36, l37] := by
      apply List.ext_getElem
      · simp [List.length_take, hls.1]
      · intro i hi1 hi2
        have hi38 : i < 38 := by rw [hls.1] at hi1; exact hi1
        by_cases h36 : i < 36
        · rw [List.getElem_append_left (by simp [List.length_take, hls.1]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take, hls.1]; omega)]
          have hlen36 : (ls.take 36).length = 36 := by simp [List.length_take, hls.1]
          interval_cases i
          · simp [hlen36, l36, List.getD_eq_getElem, hls.1]
          · simp [hlen36, l37, List.getD_eq_getElem, hls.1]
    conv_lhs => rw [hfull]
    rw [ofLimbs_append, show (ls.take 36).length = 36 by simp [List.length_take, hls.1]]
    simp only [FracCodec.ofLimbs, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm (2 ^ 32) l37]
  have hsmall_lt : FracCodec.ofLimbs ls < 2 ^ SMALL_BITS := by
    rw [hof]
    simpa only [List.drop_zero] using encode_drop_lt henc 0
  have hhi_lt51 : l36 + l37 * 2 ^ 32 < 2 ^ 51 := by
    have h1 : 2 ^ 1152 * (l36 + l37 * 2 ^ 32) < 2 ^ 1152 * 2 ^ 51 := by
      rw [← pow_add, show 1152 + 51 = SMALL_BITS by decide]
      exact lt_of_le_of_lt (Nat.le_add_left _ _) (hls_split ▸ hsmall_lt)
    exact Nat.lt_of_mul_lt_mul_left h1
  have hu2_36 : u2.getMem 0x1920#64 = BitVec.ofNat 64 l36 := by
    rw [hmem2 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; decide), hmem1]
    exact hls.2.2 36 (by decide)
  have hu2_37 : u2.getMem (0x1920#64 + 8#64) = BitVec.ofNat 64 l37 := by
    rw [hmem2 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; decide), hmem1]
    exact hls.2.2 37 (by decide)
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (l36 + l37 * 2 ^ 32) := by
    simp only [hu3, SymState.toState_getReg, symSeg5Last.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2_12, BitVec.add_zero, hu2_36, hu2_37,
      show (32#64 : Word).toNat % 64 = 32 from rfl]
    exact bv_or_shift_eq_add hl36_lt (by decide) (by
      have hmul : l37 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hl37_lt (by decide)
      have h64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega)
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 51 := by
    simp [hu3, symSeg5Last.res, RegFile.get, E.eval]
  -- 4. call of the relocated emit_var (Yukon X4b: from the second piece) + emit_var_run
  have hcCall' : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_S5V)) [callAt IDX_S5V IDX_VARHI] := hcCall
  have hst40 := step_callAt (cur := IDX_S5V) (tgt := IDX_VARHI) (by decide) (.inr ⟨by decide, by decide⟩)
    hcCall' u3 hu3pc
  have hst4 : Steps im u3 1 1 ((u3.setReg .x31 (base + BitVec.ofNat 64 (4 * IDX_S5F))).setPC
      (base - BitVec.ofNat 64 (4 * 4611686018427387609))) := by
    rw [BitVec.sub_eq_add_neg,
      show (-(BitVec.ofNat 64 (4 * 4611686018427387609)) : Word) = BitVec.ofNat 64 (4 * IDX_VARHI) from by decide]
    exact hst40
  set u4 := (u3.setReg .x31 (base + BitVec.ofNat 64 (4 * IDX_S5F))).setPC
    (base - BitVec.ofNat 64 (4 * 4611686018427387609)) with hu4
  have hreg4 : RegsPreserved [.x31] u3 u4 :=
    (setReg_regsPreserved (by decide) u3 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hbuf4 : BitBuf u4 (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) :=
    (hbuf2.of_frame (rs := []) (hreg3 .x15 (by decide)) (hreg3 .x16 (by decide)) (hreg3 .x17 (by decide))
      (fun a _ => hmem3 a) (fun _ h => by cases h)).of_frame (rs := [])
      (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
      (fun _ _ => rfl) (fun _ h => by cases h)
  obtain ⟨u5, k5, hk5, hst5, hu5pc, hreg5, hmem5, hbuf5⟩ :=
    emit_var_run hlp.emitVarHi hlp.emitVarLo hlp.emitRet u4 rfl
      (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) 51 hbuf4
      (by decide) (by decide) (by omega)
      (BitVec.ofNat 64 (l36 + l37 * 2 ^ 32))
      (by rw [bv_ofNat_toNat_of_lt (lt_trans hhi_lt51 (by decide))]; exact hhi_lt51)
      (by rw [hreg4 .x11 (by decide), hu3_11])
      (by rw [hreg4 .x12 (by decide), hu3_12])
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * IDX_S5F) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hcFlush (by decide) IDX_S5F (by decide)
  set N_final := N0 + FracCodec.encode smallRad (smallDigits p) * 2 ^ OFF_SMALL
  have hNf_eq : N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL +
      (BitVec.ofNat 64 (l36 + l37 * 2 ^ 32)).toNat * 2 ^ (OFF_SMALL + 1152) = N_final := by
    rw [bv_ofNat_toNat_of_lt (lt_trans hhi_lt51 (by decide)),
      show N_final = N0 + FracCodec.ofLimbs ls * 2 ^ OFF_SMALL by rw [hof], hls_split,
      Nat.mul_comm (2 ^ 1152) (l36 + l37 * 2 ^ 32)]
    exact nat_append_pow_eq N0 (FracCodec.ofLimbs (ls.take 36)) (l36 + l37 * 2 ^ 32) OFF_SMALL 1152
  have hP22032 : OFF_SMALL + 1152 + 51 = 22032 := by omega
  rw [hP22032, hNf_eq] at hbuf5
  have hu5_15 : u5.getReg .x15 = 2832#64 := hbuf5.dst
  have hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (N_final / 2 ^ (64 * 344)) := by
    rw [hbuf5.acc, show 22032 / 64 = 344 from rfl]
  have hobl6 : symSeg5Flush.res.obligs u5 := by
    simp only [Result.obligs, symSeg5Flush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu5_15, BitVec.add_zero, and_true]
    decide
  have hst6 := symRun_reloc symSeg5Flush indepSeg5Flush hcFlush u5 hu5pc' hobl6
  set u6 := symSeg5Flush.res.st.toState u5
    (symSeg5Flush.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * IDX_S5F)) - 0x1000#64)) with hu6
  have hreg6 : RegsPreserved [] u5 u6 := SymState.regsPreserved presSeg5Flush u5 _
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * IDX_S5R) := by
    simp only [hu6, SymState.toState_pc, symSeg5Flush.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_S5F)) _ _ (by decide)
  have hmem6 : MemEqOutside [(80, 80 + S_BYTES)] u5 u6 := by
    apply SymState.memEqOutside u5 _
    intro kv hkv a ha
    have h0 := ha (80, 80 + S_BYTES) (by simp)
    simp only [symSeg5Flush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, hu5_15, BitVec.add_zero, show (2832#64 : Word).toNat = 2832 from rfl] at this
    omega
  have hst7 := step_ret_ra hcRet u6 hu6pc
  set t := u6.setPC (u6.getReg .x1 &&& ~~~1#64) with ht
  have hreg_all : RegsPreserved leafClob s t :=
    (((((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
      hreg4 (fun _ h => h) (by decide)).trans hreg5 (fun _ h => h) (by decide)).trans
      hreg6 (fun _ h => h) (by decide)).trans (setPC_regsPreserved _ u6 _) (fun _ h => h) (fun _ h => h)
  have hwords : ∀ j < 345, t.getMem (BitVec.ofNat 64 (80 + 8 * j)) = BitVec.ofNat 64 (N_final / 2 ^ (64 * j)) := by
    intro j hj
    rw [ht, MachineState.getMem_setPC]
    by_cases h344 : j = 344
    · subst h344
      simp only [hu6, SymState.toState_getMem, symSeg5Flush.res, memEval, Addr.eval, E.eval,
        hu5_15, hu5_16, BitVec.add_zero]
      rfl
    · have hj344 : j < 344 := by omega
      have hne : BitVec.ofNat 64 (80 + 8 * j) ≠ 2832#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), show (2832#64 : Word).toNat = 2832 from rfl] at this; omega
      simp only [hu6, SymState.toState_getMem, symSeg5Flush.res, memEval, Addr.eval, E.eval,
        hu5_15, BitVec.add_zero, hne, ↓reduceIte]
      exact hbuf5.words j hj344
  have hbits_final : ∀ k < 8 * S_BYTES, N_final.testBit k = (encodeSig p).getLsbD k := by
    intro k hk
    rw [testBit_append hbuf.lt]
    by_cases hk1 : k < OFF_SMALL
    · rw [if_pos hk1]; exact hbits k hk1
    · rw [if_neg hk1]
      unfold encodeSig
      rw [ofBits_getLsbD _ _ _ hk]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hk1]
  have hmem_all : MemEqOutside [(80, 80 + S_BYTES)] s t := fun a ha => by
    rw [ht, MachineState.getMem_setPC, hmem6 a ha, hmem5 a ha, hu4, MachineState.getMem_setPC,
      MachineState.getMem_setReg, hmem3 a, hmem2 a ha, hmem1 a]
  have hu6_x1 : u6.getReg .x1 = s.getReg .x1 := by
    rw [hreg6 .x1 (by decide), hreg5 .x1 (by decide), hreg4 .x1 (by decide),
      hreg3 .x1 (by decide), hreg2 .x1 (by decide), hreg1 .x1 (by decide)]
  refine ⟨t, 4 + 235 + 5 + 1 + k5 + 1 + 1, by omega,
    Steps.of_eq ((((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7)
      (by simp [symSeg5Init.res, symSeg5Last.res, symSeg5Flush.res])
      (by simp [symSeg5Init.res, symSeg5Last.res, symSeg5Flush.res]),
    by rw [ht]; change u6.getReg .x1 &&& ~~~1#64 = _; rw [hu6_x1],
    hreg_all, hmem_all, readBuffer_of_words hwords hbits_final⟩

/-- Yukon X4b: the packer's jump to the first piece, then the last stage. -/
theorem stage5_run {im : Image} {base : Word}
    (hc5 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG5)) seg5) (hlp : HelpersAt im base)
    (hc5a : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_S5I)) seg5a)
    (hc5b : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_S5T)) seg5b)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5))
    (p : ParsedSig) (henc : Encodable p)
    (ls : List Nat) (hls : Limbs38At s ls)
    (hof : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p))
    (N0 : Nat) (hbuf : BitBuf s OFF_SMALL N0)
    (hbits : ∀ k < OFF_SMALL, N0.testBit k = (encodeSig p).getLsbD k) :
    ∃ t k, k ≤ 260 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved leafClob s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      readBuffer t 80 S_BYTES = encodeSig p := by
  have hcJ0 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG5)) [jumpAt IDX_SEG5 IDX_S5I] := hc5
  have hst0 := step_jumpAt (cur := IDX_SEG5) (tgt := IDX_S5I) (by decide) (by decide)
    hcJ0 s hpc
  obtain ⟨t, k, hk, hst, htpc, hreg, hmem, hread⟩ :=
    stage5_body_run hc5a hc5b hlp (s.setPC (base + BitVec.ofNat 64 (4 * IDX_S5I))) rfl p henc ls
      ⟨hls.1, hls.2.1, fun i hi => by rw [MachineState.getMem_setPC]; exact hls.2.2 i hi⟩ hof N0
      (hbuf.of_frame (rs := []) MachineState.getReg_setPC MachineState.getReg_setPC MachineState.getReg_setPC
        (fun _ _ => MachineState.getMem_setPC) (fun _ h => by cases h)) hbits
  refine ⟨t, 1 + k, by omega, hst0.trans hst, by rw [htpc, MachineState.getReg_setPC],
    fun r hr => (hreg r hr).trans MachineState.getReg_setPC,
    fun a ha => (hmem a ha).trans MachineState.getMem_setPC, hread⟩

end RvsPackP

/-- Relocatable pure-RV64IM signature packer (52 instructions here (Yukon X9), its helpers below it, no stack; the route operands are read
from `routeTab` at 0xfdf000, Yukon R1). -/
def packCode : List (BitVec 32) := RvsPackP.packCodeImpl

/-- Yukon R-b: the packer is the moved block `hlpPackMain` (at 0x19f8). -/
theorem packCode_eq : packCode = hlpPackMain := by decide

theorem pack_run {im : Image} {pc : Word} (h : CodeAt im pc packCode)
    (hmul : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427386630)) hlpMuladd)
    (hvar : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427387609)) hlpEmitVar)
    (htail : CodeAt im (pc - BitVec.ofNat 64 (4 * 291)) hlpPackTail)
    (hseg6 : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427387178)) hlpSeg6)
    (hseg5a : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427387257)) hlpSeg5a)
    (hseg5b : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427387144)) hlpSeg5b)
    (hseg45 : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427387839)) hlpSeg45)
    (hdA : CodeAt im (pc - BitVec.ofNat 64 (4 * 259)) hlpDispA)
    (hdB : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427387136)) hlpDispB) : PackSpec im pc := by
  intro s p nds gd hpc henc hnds hpf _hro hroute hpm hdig _hsp
  have hwc : S_BYTES = 2754 ∧ OFF_CHAIN = 91 ∧ OFF_TOP = 16184 ∧ OFF_CARRY = 16264 ∧
      OFF_STREAM = 16684 ∧ OFF_SMALL = 20829 ∧ AUTH0_LO = 105 ∧ N_MERKLE = 36 ∧
      STREAM_BITS = 4145 := by decide
  have h' : CodeAt im (pc + BitVec.ofNat 64 (4 * 0)) RvsPackP.packCodeImpl := by
    simpa [packCode] using h
  unfold RvsPackP.packCodeImpl at h'
  have p5 := h'
  have hc6 : CodeAt im (pc + BitVec.ofNat 64 (4 * RvsPackP.IDX_UNPACK)) RvsPackP.seg6 := by
    rw [RvsPackP.seg6_eq,
      show BitVec.ofNat 64 (4 * RvsPackP.IDX_UNPACK) = (-(BitVec.ofNat 64 (4 * 4611686018427387178)) : Word) from by decide,
      ← BitVec.sub_eq_add_neg]
    exact hseg6
  have hc45 : CodeAt im (pc + BitVec.ofNat 64 (4 * (RvsPackP.K4 + 60)))
      (RvsPackP.seg3b ++ RvsPackP.seg4 ++ RvsPackP.seg5 ++ RvsPackP.quad61Code) := by
    have hcore : CodeAt im (pc - BitVec.ofNat 64 (4 * 4611686018427387839)) hlpSeg45Core := by
      have r := CodeAt.sub hseg45 0 66 (by rw [hlpSeg45_length]; decide)
      rw [show (hlpSeg45.drop 0).take 66 = hlpSeg45Core by decide] at r
      simpa using r
    rw [RvsPackP.seg45_eq,
      show BitVec.ofNat 64 (4 * (RvsPackP.K4 + 60)) = (-(BitVec.ofNat 64 (4 * 4611686018427387839)) : Word) from by decide,
      ← BitVec.sub_eq_add_neg]
    exact hcore
  obtain ⟨hc345, hc61⟩ := RvsPackP.CodeAt.split hc45 (len := 64) (by
    simp only [List.length_append, RvsPackP.seg4_len]; rfl)
  obtain ⟨hc34, hc5⟩ := RvsPackP.CodeAt.split hc345 (len := 63) (by
    simp only [List.length_append, RvsPackP.seg4_len]; rfl)
  obtain ⟨hc3b, hc4⟩ := RvsPackP.CodeAt.split hc34 (len := 9) rfl
  have p3 := p5
  have hcdA : CodeAt im (pc + BitVec.ofNat 64 (4 * RvsPackP.IDX_D1)) RvsPackP.seg3dA := by
    rw [RvsPackP.seg3dA_eq,
      show BitVec.ofNat 64 (4 * RvsPackP.IDX_D1) = (-(BitVec.ofNat 64 (4 * 259)) : Word) from by decide,
      ← BitVec.sub_eq_add_neg]
    exact hdA
  have hcdB : CodeAt im (pc + BitVec.ofNat 64 (4 * RvsPackP.IDX_D2)) RvsPackP.seg3dB := by
    rw [RvsPackP.seg3dB_eq,
      show BitVec.ofNat 64 (4 * RvsPackP.IDX_D2) = (-(BitVec.ofNat 64 (4 * 4611686018427387136)) : Word) from by decide,
      ← BitVec.sub_eq_add_neg]
    exact hdB
  obtain ⟨p2, hc3⟩ := RvsPackP.CodeAt.split p3 (len := 51) (by
    simp only [List.length_append, RvsPackP.seg0_len, RvsPackP.seg1_len, RvsPackP.seg2_len])
  obtain ⟨p1, hc2⟩ := RvsPackP.CodeAt.split p2 (len := 28) (by
    simp only [List.length_append, RvsPackP.seg0_len, RvsPackP.seg1_len])
  obtain ⟨hc0', hc1⟩ := RvsPackP.CodeAt.split p1 (len := 10) RvsPackP.seg0_len
  have hc0 : CodeAt im pc RvsPackP.seg0 := by simpa using hc0'
  have htail' : CodeAt im (pc + BitVec.ofNat 64 (4 * RvsPackP.IDX_EMIT_PAIR)) RvsPackP.packTail := by
    rw [RvsPackP.packTail_eq,
      show BitVec.ofNat 64 (4 * RvsPackP.IDX_EMIT_PAIR) = (-(BitVec.ofNat 64 (4 * 291)) : Word) from by decide,
      ← BitVec.sub_eq_add_neg]
    exact htail
  have hlp : RvsPackP.HelpersAt im pc := RvsPackP.helpersAt_of_seg6 hc6 htail' hmul hvar
  have hc5a : CodeAt im (pc + BitVec.ofNat 64 (4 * RvsPackP.IDX_S5I)) RvsPackP.seg5a := by
    rw [RvsPackP.seg5a_eq,
      show BitVec.ofNat 64 (4 * RvsPackP.IDX_S5I) = (-(BitVec.ofNat 64 (4 * 4611686018427387257)) : Word) from by decide,
      ← BitVec.sub_eq_add_neg]
    exact hseg5a
  have hc5b : CodeAt im (pc + BitVec.ofNat 64 (4 * RvsPackP.IDX_S5T)) RvsPackP.seg5b := by
    rw [RvsPackP.seg5b_eq,
      show BitVec.ofNat 64 (4 * RvsPackP.IDX_S5T) = (-(BitVec.ofNat 64 (4 * 4611686018427387144)) : Word) from by decide,
      ← BitVec.sub_eq_add_neg]
    exact hseg5b
  obtain ⟨s1, k0, hk0, hst0, hs1pc, hreg0, hs1_14, hmem0, hbuf1⟩ :=
    RvsPackP.stage0_run hc0 hlp s hpc p nds hpm
  have hpm1 : PackMem s1 p nds := by
    have hge : ∀ a : Word, 2834 ≤ a.toNat → s1.getMem a = s.getMem a := fun a ha =>
      hmem0 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hge _ (by decide)]; exact hpm.r0
    · rw [hge _ (by decide)]; exact hpm.r1
    · intro l hl
      have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
        rw [show (ADDR_CTRS : Word) = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      rw [hge _ (by omega)]; exact hpm.ctr l hl
    · exact ⟨by rw [hge _ (by decide)]; exact hpm.top.1,
        by rw [hge _ (by decide)]; exact hpm.top.2⟩
    · intro l hl
      have ha0 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))).toNat = 0x1090 + 16 * (l + 1) := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) + 8#64).toNat = 0x1090 + 16 * (l + 1) + 8 := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨by rw [hge _ (by omega)]; exact (hpm.carried l hl).1,
        by rw [hge _ (by omega)]; exact (hpm.carried l hl).2⟩
    · intro i hi
      have h0 := hpm.chains i hi
      have ha0 : (BitVec.ofNat 64 (slotA i)).toNat = slotA i := bv_ofNat_toNat_of_lt (by unfold slotA; omega)
      have ha8 : (BitVec.ofNat 64 (slotA i) + 8#64).toNat = slotA i + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
      have ha16 : (BitVec.ofNat 64 (slotA i) + 16#64).toNat = slotA i + 16 := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
      exact ⟨by rw [hge _ (by rw [ha0]; unfold slotA; omega)]; exact h0.1,
        by rw [hge _ (by rw [ha8]; unfold slotA; omega)]; exact h0.2.1,
        by rw [hge _ (by rw [ha16]; unfold slotA; omega)]; exact h0.2.2⟩
    · intro t ht
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))).toNat = 0x1a20 + 8 * t := by
        rw [show (ADDR_SMALL_DIGS : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]
        omega
      unfold NonceAt; rw [hge _ (by omega)]; exact hpm.nonce t ht
    · intro j hj
      have h0 := hpm.nodes j hj
      have ha0 : (BitVec.ofNat 64 (mnodeA j)).toNat = mnodeA j := bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      have ha8 : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = mnodeA j + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      have ha16 : (BitVec.ofNat 64 (mnodeA j) + 16#64).toNat = mnodeA j + 16 := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      exact ⟨by rw [hge _ (by rw [ha0]; unfold mnodeA; omega)]; exact h0.1,
        by rw [hge _ (by rw [ha8]; unfold mnodeA; omega)]; exact h0.2.1,
        by rw [hge _ (by rw [ha16]; unfold mnodeA; omega)]; exact h0.2.2⟩
  obtain ⟨s2, k1, N2, hk1, hst1, hs2pc, hreg1, hs2_13, hs2_14, hmem1, hbuf2, hbits2, hdigs_ch⟩ :=
    RvsPackP.stage1_run hc1 hlp s1 hs1pc p nds hpm1 hs1_14 hbuf1
  have htop2 : W2At s2 ADDR_CARRY p.authTopRem := by
    have h0 : ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0x1a70 → s2.getMem a = s1.getMem a := fun a hlo hhi =>
      hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    exact ⟨by rw [h0 _ (by decide) (by decide)]; exact hpm1.top.1,
      by rw [h0 _ (by decide) (by decide)]; exact hpm1.top.2⟩
  have hcar2 : ∀ l < 4, W2At s2 (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l) := by
    intro l hl
    have h0 : ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0x1a70 → s2.getMem a = s1.getMem a := fun a hlo hhi =>
      hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    have ha0 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))).toNat = 0x1090 + 16 * (l + 1) := by
      rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    have ha8 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) + 8#64).toNat = 0x1090 + 16 * (l + 1) + 8 := by
      rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl,
        show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    exact ⟨by rw [h0 _ (by omega) (by omega)]; exact (hpm1.carried l hl).1,
      by rw [h0 _ (by omega) (by omega)]; exact (hpm1.carried l hl).2⟩
  obtain ⟨s3, k2, N3, hk2, hst2, hs3pc, hreg2, hs3_13, hs3_14, hmem2, hbuf3, hbits3, hdig_top, hdig_car⟩ :=
    RvsPackP.stage2_run hc2 hlp s2 hs2pc p henc htop2 hcar2 hs2_13 hs2_14 N2 hbuf2 hbits2
  have hmem03 : MemEqOutside [(80, 80 + S_BYTES), (0x1a48, 0x1e98)] s s3 :=
    ((hmem0.mono (fun a ha r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp))).trans
      (hmem1.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1a48, 0x1e98) (by simp); omega))).trans
      (hmem2.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1a48, 0x1e98) (by simp); omega))
  have hdig3 : DigestInMem s3 gd := by
    have hpos : ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0x1a48 → s3.getMem a = s.getMem a := fun a hlo hhi =>
      hmem03 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpos _ (by decide) (by decide)]; exact hdig.pos
    · intro l hl
      have ha : (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)).toNat = 0x10e0 + (8 + 8 * l) := by
        rw [show (ADDR_POS : Word) = BitVec.ofNat 64 0x10e0 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      rw [hpos _ (by omega) (by omega)]; exact hdig.leaf l hl
    · rw [hpos _ (by decide) (by decide)]; exact hdig.own0
    · rw [hpos _ (by decide) (by decide)]; exact hdig.uLog
    · intro r hr
      have ha : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1400 + 8 * r := by
        rw [show (ADDR_LEAVES : Word) = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      rw [hpos _ (by omega) (by omega)]; exact hdig.leaves r hr
    · intro r hr
      have ha : (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)).toNat = 0x1480 + 8 * r := by
        rw [show (ADDR_OWNERS : Word) = BitVec.ofNat 64 0x1480 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      rw [hpos _ (by omega) (by omega)]; exact hdig.owners r hr
    · intro r
      have hr := r.isLt
      have ha : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)).toNat = 0x1500 + 8 * r.val := by
        rw [show (ADDR_BGS_RK : Word) = BitVec.ofNat 64 0x1500 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      rw [hpos _ (by omega) (by omega)]; exact hdig.words r
  have hnodes3 : ∀ j < 36, NodeAt s3 (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := by
    intro j hj
    have hge : ∀ a : Word, 0x1e98 ≤ a.toNat → s3.getMem a = s.getMem a := fun a ha =>
      hmem03 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    have h0 := hpm.nodes j hj
    have ha0 : (BitVec.ofNat 64 (mnodeA j)).toNat = mnodeA j := bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
    have ha8 : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = mnodeA j + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
    have ha16 : (BitVec.ofNat 64 (mnodeA j) + 16#64).toNat = mnodeA j + 16 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
    exact ⟨by rw [hge _ (by rw [ha0]; unfold mnodeA; omega)]; exact h0.1,
      by rw [hge _ (by rw [ha8]; unfold mnodeA; omega)]; exact h0.2.1,
      by rw [hge _ (by rw [ha16]; unfold mnodeA; omega)]; exact h0.2.2⟩
  obtain ⟨s4, k3, cyc3, N4, hk3, hcyc3, hst3, hs4pc, hreg3, hs4_14, hmem3, hbuf4, hbits4, hdig_hi⟩ :=
    RvsPackP.stage3_run hc3 hcdA hcdB hc3b hlp s3 hs3pc p nds gd hnds hpf hdig3
      (hroute.frame hmem03 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (left; decide))) hnodes3 hs3_13 hs3_14 N3 hbuf3 hbits3
  have hdigs4 : RvsPackP.AllSmallDigsAt s4 p := by
    intro k hk
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    by_cases h5 : k < 5
    · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
        hmem03 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]
      have hn := hpm.nonce k h5
      unfold NonceAt at hn
      rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + k)) = BitVec.ofNat 64 (0x1a20 + 8 * k) from by
        rw [show (ADDR_SMALL_DIGS : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add]; congr 1; omega] at hn
      rw [hn]
      apply congrArg (BitVec.ofNat 64)
      unfold ParsedSig.non smallDigits
      rw [dif_pos h5]
      interval_cases k <;> rfl
    · by_cases h10 : k < 10
      · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]
        by_cases hk5 : k = 5
        · subst hk5; rw [hdig_top]; rfl
        · have hk6 : 6 ≤ k := by omega
          have hl : k - 6 < 4 := by omega
          have h := hdig_car (k - 6) hl
          rw [show 6 + (k - 6) = k by omega] at h
          rw [h]; apply congrArg (BitVec.ofNat 64)
          unfold ParsedSig.carried smallDigits
          rw [dif_pos hl]
          interval_cases k <;> rfl
      · by_cases h143 : k < 143
        · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega),
            hmem2 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]
          have h := hdigs_ch (k - 10) (by omega)
          rw [show 10 + (k - 10) = k by omega] at h
          rw [h]; apply congrArg (BitVec.ofNat 64)
          by_cases hk10 : k = 10
          · subst hk10; rfl
          · unfold smallDigits
            rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
              List.getElem_append_left (by simp [N_CHAINS]; omega),
              List.getElem_append_right (by simp; omega)]
            simp [show 1 + (k - 11) = k - 10 by omega]
        · have hj : k - 143 < 36 := by omega
          have h := hdig_hi (k - 143) hj
          rw [show 143 + (k - 143) = k by omega] at h
          rw [h, dif_pos (by change k - 143 < 36; omega)]; apply congrArg (BitVec.ofNat 64)
          unfold smallDigits
          rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
            List.getElem_append_right (by simp [N_CHAINS]; omega)]
          simp [N_CHAINS]
  obtain ⟨s5, ls, hst4, hs5pc, hreg4, hmem4, hls5, hof5⟩ :=
    RvsPackP.stage4_run hc4 hlp hc61 s4 hs4pc p henc hs4_14 hdigs4
  have hbuf5 : RvsPackP.BitBuf s5 OFF_SMALL N4 :=
    hbuf4.of_frame (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide)) hmem4
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; omega)
  obtain ⟨t, k5, hk5, hst5, htpc, hreg5, hmem5, hread⟩ :=
    RvsPackP.stage5_run hc5 hlp hc5a hc5b s5 hs5pc p henc ls hls5 hof5 N4 hbuf5 hbits4
  have hreg05 : RegsPreserved leafClob s s5 :=
    (((hreg0.trans hreg1 (fun _ h => h) (fun _ h => h)).trans hreg2 (fun _ h => h) (fun _ h => h)).trans
      hreg3 (fun _ h => h) (fun _ h => h)).trans hreg4 (fun _ h => h) (by decide)
  have hreg_all : RegsPreserved callerClob s t :=
    (hreg05.trans hreg5 (fun _ h => h) (fun _ h => h)).mono (by decide)
  have htpc' : t.pc = s.getReg .x1 &&& ~~~1#64 := by
    rw [htpc, hreg05 .x1 (by decide)]
  have hmem_core : MemEqOutside [(80, 80 + S_BYTES), (0x1800, 0x1fd0)] s t :=
    (((hmem03.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1800, 0x1fd0) (by simp); omega)).trans
      (hmem3.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1800, 0x1fd0) (by simp); omega))).trans
      (hmem4.mono (fun a ha r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        have := ha (0x1800, 0x1fd0) (by simp); omega))).trans
      (hmem5.mono (fun a ha r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ha _ (by simp)))
  have hmem_final : MemEqOutside [(80, 80 + S_BYTES), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] s t :=
    hmem_core.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ha _ (by simp)
      · exact ha _ (by simp))
  exact ⟨t, k0 + k1 + k2 + k3 + 16749 + k5, k0 + k1 + k2 + cyc3 + 22557 + k5,
    by omega, by omega,
    ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5,
    ⟨htpc', hreg_all, hmem_final⟩, hread⟩

end ShrincsGolfCandidate.S2769.Machine
