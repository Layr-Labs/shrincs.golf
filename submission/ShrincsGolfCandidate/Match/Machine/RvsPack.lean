-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-!
# Relocatable RV64IM signature packer for the 2,754-byte signer (`RvsPack.lean`)

Self-contained, pure RV64IM machine code (`packCode`, 942 words) and correctness
proof (`pack_run : PackSpec im pc`) matching the `IfaceSign` contract.

- Reads only `PackMem` and `DigestInMem` (`lf1`, `lf3`); does not read rodata.
- Uses zero stack, preserves `ra`, `sp`, and all callee-saved registers (only
  clobbers `leafClob ⊆ callerClob`).
- Writes only aligned words in `[80, 2834)` (words `0..344`, ending at `2832`)
  and `[0x1800, 0x1fb8) ⊆ [0x1800, 0x1fd0)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

namespace RvsPackP

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: RV64IM Encoders & Modular Program Layout (942 words)
    ============================================================================ -/

def encADDI (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7

def encLD (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7

def encLUI (rd : BitVec 5) (imm20 : BitVec 20) : BitVec 32 :=
  imm20 ++ rd ++ 0x37#7

def encJAL (rd : BitVec 5) (imm : BitVec 21) : BitVec 32 :=
  imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
    imm.extractLsb' 12 8 ++ rd ++ 0x6f#7

/-- 2-instruction immediate load for `0 ≤ val < 2^30`. -/
def encLI31 (rd : BitVec 5) (val : Nat) : List (BitVec 32) :=
  let hi : Nat := (val + 2048) / 4096
  let lo : BitVec 12 := BitVec.ofNat 12 (val % 4096)
  [encLUI rd (BitVec.ofNat 20 hi), encADDI rd rd lo]

/-- 2-instruction immediate load for any 32-bit unsigned value `0 ≤ val < 2^32`
(sets low 32 bits of `rd` to `val`, sign-extending bit 31). -/
def encLI32 (rd : BitVec 5) (val : Nat) : List (BitVec 32) :=
  let hi : Nat := ((val + 2048) / 4096) % 2 ^ 20
  let lo : BitVec 12 := BitVec.ofNat 12 (val % 4096)
  [encLUI rd (BitVec.ofNat 20 hi), encADDI rd rd lo]

/-- Fixed-operand `mul x11, x11, x5` and `add x11, x11, x5`. -/
def W_MUL_11_5 : BitVec 32 := 0x025585b3#32
def W_ADD_11_5 : BitVec 32 := 0x005585b3#32
def W_RET_T6   : BitVec 32 := 0x000f8067#32
def W_RET_RA   : BitVec 32 := 0x00008067#32

/-- Segment word offsets in `packCode` (388 words total). -/
abbrev IDX_SEG0      : Nat := 0
abbrev IDX_SEG1      : Nat := 10
abbrev IDX_SEG2      : Nat := 28
abbrev IDX_SEG3      : Nat := 51
abbrev IDX_SEG4      : Nat := 195
abbrev IDX_SEG5      : Nat := 266
abbrev IDX_PACK_PAIR : Nat := 291
abbrev IDX_PACK_SLOT : Nat := 296
abbrev IDX_PACK_PATH : Nat := 308
abbrev IDX_EMIT_PAIR : Nat := 333
abbrev IDX_EMIT_VAR  : Nat := 340
abbrev IDX_HORNER4   : Nat := 351
abbrev IDX_MULADD    : Nat := 373

def callAt (cur tgt : Nat) : BitVec 32 :=
  encJAL 31#5 (BitVec.ofNat 21 (4 * (tgt - cur)))

def call30At (cur tgt : Nat) : BitVec 32 :=
  encJAL 30#5 (BitVec.ofNat 21 (4 * (tgt - cur)))

def jumpAt (cur tgt : Nat) : BitVec 32 :=
  encJAL 0#5 (BitVec.ofNat 21 (4 * (tgt - cur)))

/-! ### Stage 0 [0..10): init bit-buffer + emit 91-bit salt -/

def seg0_pre : List (BitVec 32) :=
  [0x00002737#32, 0xa2070713#32, 0x05000793#32, 0x00000813#32,
   0x00000893#32, 0x000012b7#32, 0x0602b503#32, 0x0682b583#32, 0x01b00613#32]

def seg0 : List (BitVec 32) :=
  seg0_pre ++ [callAt 9 IDX_EMIT_PAIR]

/-! ### Stage 1 [10..28): 133 chains loop -/

def seg1_init : List (BitVec 32) :=
  [0x000026b7#32, 0x00003e37#32, 0x0a0e0e13#32, 0x05070e93#32]

def seg1_body : List (BitVec 32) :=
  [0x0006b503#32, 0x0086b583#32, 0x0106b303#32, 0x0395d393#32, 0x00731313#32,
   0x0063e3b3#32, 0x007eb023#32, 0x00759593#32, 0x0075d593#32, 0x03900613#32]

def seg1_tail : List (BitVec 32) :=
  [0x02068693#32, 0x008e8e93#32, 0xfdc6e6e3#32]

def seg1 : List (BitVec 32) :=
  seg1_init ++ seg1_body ++ [callAt 24 IDX_EMIT_PAIR] ++ seg1_tail

/-! ### Stage 2 [28..51): authTopRem + 4 carried remainders -/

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

/-! ### Stage 3 [51..195): route dispatch & shared 42-pair EVEN DAG (144 words) -/

def seg3_disp_pre : List (BitVec 32) :=
  [0x000012b7#32, 0x0f02b303#32, 0x1002b383#32, 0x3c033313#32, 0x00134313#32,
   0x1383b393#32, 0x0013c393#32, 0x00139393#32, 0x00736333#32]

def seg3_h0 : List (BitVec 32) := [0x14030263#32]
def seg3_h3 : List (BitVec 32) := [0x00300293#32, 0x0c530c63#32]
def seg3_hs : List (BitVec 32) := [0xe0673423#32]
def seg3_disp_head : List (BitVec 32) := seg3_h0 ++ seg3_h3 ++ seg3_hs

def encSlot (m k : Nat) : Nat := m + 1024 * k

def encPair (m0 k0 m1 k1 : Nat) : Nat := encSlot m0 k0 + 65536 * encSlot m1 k1

def pairCallCode (f : Fin 4) (j cur : Nat) : List (BitVec 32) :=
  encLI32 5#5 (encPair ((routeMods f).getD j 1) ((routeDigitIndices f).getD j 0)
    ((routeMods f).getD (j + 1) 1) ((routeDigitIndices f).getD (j + 1) 0)) ++
  [call30At (cur + 2) IDX_PACK_PAIR]

def pairRangeCode (f : Fin 4) (start baseIdx : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => pairRangeCode f start baseIdx n ++ pairCallCode f (start + 2 * n) (baseIdx + 3 * n)

def seg3_r12_pre : List (BitVec 32) := pairRangeCode 1 0 64 7
def seg3_r12_mid : List (BitVec 32) := [0xe0873303#32, 0x00100293#32, 0x12530663#32]
def seg3_r2_pair : List (BitVec 32) := pairRangeCode 2 14 88 1
def seg3_s23     : List (BitVec 32) := pairRangeCode 2 16 91 8
def seg3_j_tail4 : List (BitVec 32) := [0x1280006f#32]
def seg3_r3_pre  : List (BitVec 32) := pairRangeCode 3 0 116 8
def seg3_j_s23   : List (BitVec 32) := [0xf3dff06f#32]
def seg3_r0_pre  : List (BitVec 32) := pairRangeCode 0 0 141 7
def seg3_s01     : List (BitVec 32) := pairRangeCode 0 14 162 9
def seg3_tail4   : List (BitVec 32) := pairRangeCode 0 32 189 2

def seg3 : List (BitVec 32) :=
  seg3_disp_pre ++ seg3_disp_head ++ seg3_r12_pre ++ seg3_r12_mid ++
  seg3_r2_pair ++ seg3_s23 ++ seg3_j_tail4 ++ seg3_r3_pre ++ seg3_j_s23 ++
  seg3_r0_pre ++ seg3_s01 ++ seg3_tail4

/-! ### Stage 4 [195..266): zero 38 limbs + Horner4 encoding of 179 small digits (71 words) -/

def seg4_zero_pre : List (BitVec 32) :=
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32]

def seg4_zero : List (BitVec 32) := seg4_zero_pre ++ CODE_zeroLoop

def seg4_x12_init : List (BitVec 32) := [0x57870613#32]

def encQuad (rs : List Nat) : Nat :=
  rs.getD 0 0 + 256 * (rs.getD 1 0 + 256 * (rs.getD 2 0 + 256 * rs.getD 3 0))

def horner4CallCode (rs : List Nat) (cur : Nat) : List (BitVec 32) :=
  encLI32 5#5 (encQuad rs) ++ [call30At (cur + 2) IDX_HORNER4]

/-- Inner Horner multiply-add sequence for prefix `rs` starting at digit index `st`.
Given `x11 = acc`, computes `encode rs ds + rs.prod * acc` in `x11`. -/
def hornerSteps (st : Nat) : List Nat → List (BitVec 32)
  | [] => []
  | r :: rs =>
    hornerSteps (st + 1) rs ++
      [encADDI 5#5 0#5 (BitVec.ofNat 12 r),
       W_MUL_11_5,
       encLD 5#5 14#5 (BitVec.ofNat 12 (8 * st)),
       W_ADD_11_5]

/-- Complete Horner group for non-empty radix list `rs` at digit `st` and word index `cur`:
loads top digit, folds `rs.dropLast`, loads `rs.prod`, calls `muladd_limbs32`. -/
def hornerGroupCode (st cur : Nat) (rs : List Nat) : List (BitVec 32) :=
  let init := [encLD 11#5 14#5 (BitVec.ofNat 12 (8 * (st + rs.length - 1)))]
  let body := hornerSteps st rs.dropLast
  let mulIdx := cur + 1 + 4 * rs.dropLast.length + 2
  init ++ body ++ encLI31 10#5 rs.prod ++ [callAt mulIdx IDX_MULADD]

/-- 9 path quads: indices 175..178 down to 143..146 (`q = 8` down to `0`). -/
def pathQuadsCode : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 =>
    let q := 8 - n
    let st := 143 + 4 * q
    let cur := 203 + 3 * n
    pathQuadsCode n ++ horner4CallCode ((smallRad.drop st).take 4) cur

def seg4_chains_call : List (BitVec 32) := horner4CallCode [135, 135, 135, 135] 230
def seg4_chains_tail : List (BitVec 32) := [0x03870313#32, 0xfe6618e3#32]
def seg4_chains : List (BitVec 32) := seg4_chains_call ++ seg4_chains_tail

def seg4_h1 : List (BitVec 32) := horner4CallCode ((smallRad.drop 7).take 4) 235
def seg4_h0 : List (BitVec 32) := hornerGroupCode 0 238 (smallRad.take 7)

def seg4 : List (BitVec 32) :=
  seg4_zero ++ seg4_x12_init ++ pathQuadsCode 9 ++ seg4_chains ++ seg4_h1 ++ seg4_h0

/-! ### Stage 5 [266..291): emit 1203-bit `small`, flush final word, return -/

def seg5_init : List (BitVec 32) :=
  [0x00002637#32, 0x80060613#32, 0x000026b7#32, 0x92068693#32]

def seg5_loop : List (BitVec 32) :=
  [0x00063503#32, 0x00863303#32, 0x02031313#32, 0x00656533#32,
   0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32,
   0x00155813#32, 0xfff8c293#32, 0x00585833#32, 0x01060613#32, 0xfcd668e3#32]

def seg5_last : List (BitVec 32) :=
  [0x00063583#32, 0x00863303#32, 0x02031313#32, 0x0065e5b3#32, 0x03300613#32]

def seg5_flush : List (BitVec 32) := [0x0107b023#32]

def seg5 : List (BitVec 32) :=
  seg5_init ++ seg5_loop ++ seg5_last ++ [callAt 288 IDX_EMIT_VAR] ++ seg5_flush ++ [W_RET_RA]

/-! ### Helpers [291..388): `pack_pair`, `pack_slot1`, `pack_path`, `emit_pair`, `horner4`, `muladd` -/

def hlp_pack_pair_pre  : List (BitVec 32) := [0xe0573023#32]
def hlp_pack_pair_call : List (BitVec 32) := [callAt 292 IDX_PACK_SLOT]
def hlp_pack_pair_post : List (BitVec 32) := [0xe0073283#32, 0x0102d293#32, 0x000f0f93#32]

def hlp_pack_slot_pre : List (BitVec 32) :=
  [0x3ff2f513#32, 0x00a2d613#32, 0x03f67613#32, 0x08f60613#32,
   0x00361613#32, 0x03800593#32, 0x00050e13#32]

def hlp_ctz_check : List (BitVec 32) := [0x001e7e93#32, 0x000e9863#32]
def hlp_ctz_dec   : List (BitVec 32) := [0x001e5e13#32, 0xfff58593#32]
def hlp_ctz_jmp   : List (BitVec 32) := [0xff1ff06f#32]

def hlp_pack_path : List (BitVec 32) :=
  [0x0006b303#32, 0x0086b383#32, 0x02068693#32, 0x02a3de33#32, 0x02a3feb3#32,
   0x020e9e93#32, 0x02035293#32, 0x005eeeb3#32, 0x02aed3b3#32, 0x02aefeb3#32,
   0x020e9e93#32, 0x02031293#32, 0x0202d293#32, 0x005eeeb3#32, 0x02aed2b3#32,
   0x02039393#32, 0x0053e533#32, 0x00be52b3#32, 0x00c70333#32, 0x00533023#32,
   0x00058613#32, 0x04000293#32, 0x40c282b3#32, 0x005e15b3#32, 0x0055d5b3#32]

def hlp_emit64 : List (BitVec 32) :=
  [0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32,
   0x00155813#32, 0xfff8c293#32, 0x00585833#32]

def hlp_emit_var_hi : List (BitVec 32) :=
  [0x011592b3#32, 0x00586833#32, 0x00c888b3#32, 0x0408b293#32, 0x00029c63#32]

def hlp_emit_var_lo : List (BitVec 32) :=
  [0x0107b023#32, 0x00878793#32, 0xfc088893#32, 0x411602b3#32, 0x0055d833#32]

def hlp_horner4 : List (BitVec 32) :=
  [0x01863583#32, 0x0102d313#32, 0x0ff37313#32, 0x026585b3#32, 0x01063383#32,
   0x007585b3#32, 0x0082d393#32, 0x0ff3f393#32, 0x027585b3#32, 0x02730533#32,
   0x00863303#32, 0x006585b3#32, 0x0ff2f313#32, 0x026585b3#32, 0x02650533#32,
   0x00063383#32, 0x007585b3#32, 0x0182d293#32, 0x0ff2f293#32, 0x02550533#32,
   0xfe060613#32, 0x000f0f93#32]

def hlp_muladd_pre : List (BitVec 32) :=
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32, 0x00058393#32]

def hlp_muladd_loop : List (BitVec 32) :=
  [0x0002be03#32, 0x02ae0e33#32, 0x007e0e33#32, 0x020e1e93#32, 0x020ede93#32,
   0x01d2b023#32, 0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32]

def seg6 : List (BitVec 32) :=
  hlp_pack_pair_pre ++ hlp_pack_pair_call ++ hlp_pack_pair_post ++
  hlp_pack_slot_pre ++ hlp_ctz_check ++ hlp_ctz_dec ++ hlp_ctz_jmp ++
  hlp_pack_path ++ hlp_emit64 ++ hlp_emit_var_hi ++ hlp_emit_var_lo ++ [W_RET_T6] ++
  hlp_horner4 ++ hlp_muladd_pre ++ hlp_muladd_loop ++ [W_RET_T6]

def packCodeImpl : List (BitVec 32) :=
  seg0 ++ seg1 ++ seg2 ++ seg3 ++ seg4 ++ seg5 ++ seg6

/-! ### Segment length lemmas (zero whole-program unfolding) -/

theorem seg0_len : seg0.length = 10 := rfl
theorem seg1_len : seg1.length = 18 := rfl
theorem seg2_len : seg2.length = 23 := rfl

theorem pairRangeCode_len (f : Fin 4) (start b n : Nat) :
    (pairRangeCode f start b n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairRangeCode, pairCallCode, encLI32, ih]; omega

theorem seg3_len : seg3.length = 144 := by
  simp only [seg3, seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs,
    seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, seg3_s23, seg3_j_tail4,
    seg3_r3_pre, seg3_j_s23, seg3_r0_pre, seg3_s01, seg3_tail4,
    List.length_append, List.length_cons, List.length_nil, pairRangeCode_len]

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

theorem horner4CallCode_len (rs : List Nat) (cur : Nat) :
    (horner4CallCode rs cur).length = 3 := rfl

theorem pathQuadsCode_len (n : Nat) :
    (pathQuadsCode n).length = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pathQuadsCode, List.length_append, ih, horner4CallCode_len]; omega

theorem seg4_len : seg4.length = 71 := by
  have h0 : (smallRad.take 7).length = 7 := by
    simp [List.length_take, smallRad_length]
  have hh0 : seg4_h0.length = 28 := by
    rw [seg4_h0, hornerGroupCode_len 0 238 _ (by intro he; rw [he] at h0; cases h0), h0]
  simp only [seg4, seg4_zero, seg4_zero_pre, CODE_zeroLoop, seg4_x12_init,
    seg4_chains, seg4_chains_call, seg4_chains_tail, seg4_h1,
    List.length_append, List.length_cons, List.length_nil,
    pathQuadsCode_len, horner4CallCode_len, hh0]

theorem seg5_len : seg5.length = 25 := rfl
theorem seg6_len : seg6.length = 97 := rfl

theorem packCodeImpl_len : packCodeImpl.length = 388 := by
  simp only [packCodeImpl, List.length_append, seg0_len, seg1_len, seg2_len, seg3_len,
    seg4_len, seg5_len, seg6_len]

/-! ============================================================================
    SECTION 2: `CodeAt` Splitters & Parametric 1-Instruction Step Lemmas
    ============================================================================ -/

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

/-- Helper: bit extraction on concatenated BitVecs. -/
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

/-! ### Parametric sign-extension & single-step execution lemmas -/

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
    (hcur : cur < tgt) (hlim : 4 * (tgt - cur) < 2 ^ 20)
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
    rw [hpc, signExtend21_ofNat_lt hlim, pc_add_off]
    congr 2; omega
  rw [h1, h2] at hs
  exact Steps.step hf hs (Steps.refl _)

theorem step_call30At {im : Image} {base : Word} {cur tgt : Nat}
    (hcur : cur < tgt) (hlim : 4 * (tgt - cur) < 2 ^ 20)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [call30At cur tgt])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1
      ((s.setReg .x30 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
        (base + BitVec.ofNat 64 (4 * tgt))) := by
  have heven : (BitVec.ofNat 21 (4 * (tgt - cur))).getLsbD 0 = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
  have hf : fetch im s = some (.base (.JAL .x30 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
    rw [hc.fetch s hpc]; exact decode_encJAL 30#5 _ heven
  have hs : ordinaryStep s (.base (.JAL .x30 (BitVec.ofNat 21 (4 * (tgt - cur))))) =
      some ((s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  have h1 : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [hpc]; exact pc_add4 base cur
  have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))) =
      base + BitVec.ofNat 64 (4 * tgt) := by
    rw [hpc, signExtend21_ofNat_lt hlim, pc_add_off]
    congr 2; omega
  rw [h1, h2] at hs
  exact Steps.step hf hs (Steps.refl _)

theorem step_jumpAt {im : Image} {base : Word} {cur tgt : Nat}
    (hcur : cur < tgt) (hlim : 4 * (tgt - cur) < 2 ^ 20)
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
    rw [hpc, signExtend21_ofNat_lt hlim, pc_add_off]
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

/-- `LUI rd, hi; ADDI rd, rd, lo` loads `val` for any `val < 2^30` and `rd ≠ 0`. -/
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

/-- `LUI rd, hi; ADDI rd, rd, lo` loads any 32-bit unsigned `val < 2^32` into the low 32 bits of `rd`. -/
theorem step_li32 {im : Image} {pc : Word} {rd : BitVec 5} (hrd : RiscvZkvm.Interpreter.regOfBits rd ≠ .x0)
    {val : Nat} (hval : val < 2 ^ 32)
    (hc : CodeAt im pc (encLI32 rd val)) (s : MachineState) (hpc : s.pc = pc) :
    ∃ w : Word, Steps im s 2 2
      ((s.setReg (RiscvZkvm.Interpreter.regOfBits rd) w).setPC (pc + 8#64)) ∧
      w.toNat % 2 ^ 32 = val := by
  unfold encLI32 at hc
  set hi := ((val + 2048) / 4096) % 2 ^ 20
  set lo := BitVec.ofNat 12 (val % 4096)
  have h1 : CodeAt im pc [encLUI rd (BitVec.ofNat 20 hi)] :=
    CodeAt.append_left (b := [encADDI rd rd lo]) hc
  have h2 : CodeAt im (pc + 4#64) [encADDI rd rd lo] := by
    simpa using CodeAt.append_right (a := [encLUI rd (BitVec.ofNat 20 hi)]) hc
  have s1 := step_lui h1 s hpc
  set wHi : Word := ((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).signExtend 64
  set u := (s.setReg (RiscvZkvm.Interpreter.regOfBits rd) wHi).setPC (pc + 4#64)
  have s2 := step_addi h2 u rfl
  set w : Word := wHi + signExtend12 lo
  have hwHi_mod : wHi.toNat % 2 ^ 32 = hi * 4096 := by
    have hhi_lt : hi < 2 ^ 20 := Nat.mod_lt _ (by decide)
    have h32 : ((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).toNat = hi * 4096 := by
      simp only [BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt hhi_lt, Nat.mod_eq_of_lt (by omega : hi < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : hi * 2 ^ 12 < 2 ^ 32)]
      omega
    have hse : wHi.toNat % 2 ^ 32 = ((BitVec.ofNat 20 hi).zeroExtend 32 <<< 12).toNat := by
      have htr : wHi.setWidth 32 = (BitVec.ofNat 20 hi).zeroExtend 32 <<< 12 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi'
        simp [wHi, BitVec.getLsbD_signExtend, hi']; omega
      rw [← BitVec.toNat_setWidth, htr]
    rw [hse, h32]
  have hw_mod : w.toNat % 2 ^ 32 = val := by
    have hadd : w.toNat % 2 ^ 32 = (wHi.toNat % 2 ^ 32 + (signExtend12 lo).toNat % 2 ^ 32) % 2 ^ 32 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod]
    rw [hadd, hwHi_mod]
    have hmod4 : val % 4096 < 4096 := Nat.mod_lt _ (by decide)
    by_cases hlo : val % 4096 < 2048
    · have hhi_eq : hi = val / 4096 := by
        simp only [hi]; rw [show (val + 2048) / 4096 = val / 4096 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have hse : (signExtend12 lo).toNat = val % 4096 := by
        rw [signExtend12_ofNat_lt hlo, bv_ofNat_toNat_of_lt (by omega)]
      rw [hhi_eq, hse, Nat.mod_eq_of_lt (by omega : val % 4096 < 2 ^ 32)]
      rw [show val / 4096 * 4096 + val % 4096 = val by omega, Nat.mod_eq_of_lt hval]
    · have hmsb : lo.msb = true := by
        rw [BitVec.msb_eq_decide]
        simp only [lo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod4]
        exact decide_eq_true (by omega)
      have hse : (signExtend12 lo).toNat % 2 ^ 32 = 2 ^ 32 - (4096 - val % 4096) := by
        unfold signExtend12
        rw [BitVec.toNat_signExtend, hmsb]
        simp only [↓reduceIte, BitVec.toNat_setWidth, lo, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hmod4, Nat.mod_eq_of_lt (by omega : val % 4096 < 2 ^ 64)]
        omega
      rw [hse]
      have hhi_eq : (hi * 4096 + (2 ^ 32 - (4096 - val % 4096))) % 2 ^ 32 = val := by
        have hq : (val + 2048) / 4096 = val / 4096 + 1 := by omega
        simp only [hi, hq]
        by_cases hwrap : val / 4096 + 1 < 2 ^ 20
        · rw [Nat.mod_eq_of_lt hwrap]
          have : (val / 4096 + 1) * 4096 + (2 ^ 32 - (4096 - val % 4096)) = val + 2 ^ 32 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hval]
        · have htop : val / 4096 + 1 = 2 ^ 20 := by omega
          rw [htop, Nat.mod_self, Nat.zero_mul, Nat.zero_add]
          have : 2 ^ 32 - (4096 - val % 4096) = val := by omega
          rw [this, Nat.mod_eq_of_lt hval]
      exact hhi_eq
  have heq : (u.setReg (RiscvZkvm.Interpreter.regOfBits rd)
      (u.getReg (RiscvZkvm.Interpreter.regOfBits rd) + signExtend12 lo)).setPC (pc + 4#64 + 4#64) =
      (s.setReg (RiscvZkvm.Interpreter.regOfBits rd) w).setPC (pc + 8#64) := by
    have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
    have huget : u.getReg (RiscvZkvm.Interpreter.regOfBits rd) = wHi := by
      simp only [u, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]
    rw [huget, hpc8]
    simp only [u, MachineState.setPC, MachineState.setReg, if_neg hrd]
    congr 1; funext r; by_cases h : r = RiscvZkvm.Interpreter.regOfBits rd <;> simp [h, w]
  rw [heq] at s2
  exact ⟨w, s1.trans s2, hw_mod⟩

theorem bv_shr_and_of_mod {w : Word} {val n k m : Nat}
    (hw : w.toNat % 2 ^ n = val) (hkm : k + m ≤ n) (hm : m < 64) :
    (w >>> k) &&& BitVec.ofNat 64 (2 ^ m - 1) = BitVec.ofNat 64 (val / 2 ^ k % 2 ^ m) := by
  have hm_lt : 2 ^ m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hm
  have h1 : (w.toNat / 2 ^ k) % 2 ^ m = val / 2 ^ k % 2 ^ m := by
    have hsplit : w.toNat = val + 2 ^ k * (2 ^ m * (2 ^ (n - k - m) * (w.toNat / 2 ^ n))) := by
      have hdiv : w.toNat = val + 2 ^ n * (w.toNat / 2 ^ n) := by
        have := Nat.mod_add_div w.toNat (2 ^ n); omega
      have hpow : 2 ^ n = 2 ^ k * (2 ^ m * 2 ^ (n - k - m)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      generalize w.toNat / 2 ^ n = q at hdiv ⊢
      rw [hdiv, hpow]; ring
    conv_lhs => rw [hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (by omega : 2 ^ m - 1 < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod, h1,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) hm_lt)]

theorem bv_and_of_mod {w : Word} {val n m : Nat}
    (hw : w.toNat % 2 ^ n = val) (hmn : m ≤ n) (hm : m < 64) :
    w &&& BitVec.ofNat 64 (2 ^ m - 1) = BitVec.ofNat 64 (val % 2 ^ m) := by
  simpa using bv_shr_and_of_mod hw (k := 0) (by omega) hm

/-! ============================================================================
    SECTION 3: `BitBuf` Invariant & Helper Routine Specifications
    ============================================================================ -/

/-- Packed output-buffer invariant: `P` bits written (`N < 2^P`) across words `0 .. P/64 - 1`
at `80 + 8*w`, with partial high bits in `x16`, bit count `P % 64` in `x17`, and write cursor
`80 + 8*(P/64)` in `x15`. -/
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

/-- Appending `v < 2^W` at bit position `P` onto `N < 2^P`. -/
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

/-! ### Helper `emit64` (`hlp_emit64` at `IDX_EMIT_PAIR = 909`) -/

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

/-! ### Helper `emit_var` (`hlp_emit_var_hi ++ hlp_emit_var_lo ++ [W_RET_T6]` at `916..927`) -/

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
  · -- Fast path: no flush, BNE taken to pc + 40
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
  · -- Slow path: flush word at dst, fall through to hlp_emit_var_lo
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

/-- `emit_var` (entry at `IDX_EMIT_VAR = 916`) including `ret t6`. -/
theorem emit_var_run {im : Image} {base : Word}
    (hcHi : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) hlp_emit_var_hi)
    (hcLo : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 5))) hlp_emit_var_lo)
    (hcRet : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 10))) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR))
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + W ≤ 22032)
    (v : Word) (hv : v.toNat < 2 ^ W)
    (hx11 : s.getReg .x11 = v) (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, k ≤ 11 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + W) (N + v.toNat * 2 ^ P) := by
  have hcLo' : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR) + 20#64) hlp_emit_var_lo :=
    CodeAt.of_eq_pc hcLo (by rw [BitVec.add_assoc, bv_ofNat_add]; rfl)
  obtain ⟨u, k, hk, hst1, hupc, hreg1, hmem1, hbuf1⟩ :=
    emit_var_body_run hcHi hcLo' s hpc P N W hbuf hW1 hW63 hPW v hv hx11 hx12
  have hupc' : u.pc = base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 10)) := by
    rw [hupc, BitVec.add_assoc, bv_ofNat_add]; rfl
  have hst2 := step_ret_t6 hcRet u hupc'
  refine ⟨u.setPC (u.getReg .x31 &&& ~~~1#64), k + 1, by omega, hst1.trans hst2,
    by change u.getReg .x31 &&& ~~~1#64 = _; rw [hreg1 .x31 (by decide)],
    hreg1.trans (setPC_regsPreserved _ u _) (fun _ h => h) (fun _ h => h),
    hmem1.trans (fun _ _ => rfl),
    hbuf1.of_frame (rs := []) rfl rfl rfl (fun _ _ => rfl) (fun _ h => by cases h)⟩

/-- `emit_pair` (entry at `IDX_EMIT_PAIR = 909`): emits `x10` (64 bits) then `x11` (`W` bits)
and returns via `x31`. -/
theorem emit_pair_run {im : Image} {base : Word}
    (hc64 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64)
    (hcHi : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) hlp_emit_var_hi)
    (hcLo : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 5))) hlp_emit_var_lo)
    (hcRet : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 10))) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR))
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + 64 + W ≤ 22032)
    (v0 v1 : Word) (hv1 : v1.toNat < 2 ^ W)
    (hx10 : s.getReg .x10 = v0) (hx11 : s.getReg .x11 = v1)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, k ≤ 18 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + 64 + W) (N + (v0.toNat + v1.toNat * 2 ^ 64) * 2 ^ P) := by
  obtain ⟨u, hst1, hupc, hreg1, hmem1, hbuf1⟩ :=
    emit64_run hc64 s hpc P N hbuf (by omega) v0 hx10
  have hupc' : u.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR) := by
    rw [hupc, BitVec.add_assoc, bv_ofNat_add]; rfl
  obtain ⟨t, k, hk, hst2, htpc, hreg2, hmem2, hbuf2⟩ :=
    emit_var_run hcHi hcLo hcRet u hupc' (P + 64) (N + v0.toNat * 2 ^ P) W hbuf1
      hW1 hW63 hPW v1 hv1 (by rw [hreg1 .x11 (by decide), hx11]) (by rw [hreg1 .x12 (by decide), hx12])
  have hN : N + v0.toNat * 2 ^ P + v1.toNat * 2 ^ (P + 64) =
      N + (v0.toNat + v1.toNat * 2 ^ 64) * 2 ^ P := by
    rw [pow_add]; ring
  rw [hN] at hbuf2
  exact ⟨t, 7 + k, by omega, hst1.trans hst2,
    by rw [htpc, hreg1 .x31 (by decide)],
    hreg1.trans hreg2 (by decide) (fun _ h => h),
    hmem1.trans hmem2, hbuf2⟩

/-! ### Helper `pack_path_node` (`hlp_pack_path` at `IDX_PACK_PATH = 884`, falls into `emit_pair`) -/

shrincs_block symPackPath := symRun {} hlp_pack_path 0x1000#64 40
private theorem indepPackPath : allPcIndep hlp_pack_path = true := rfl
private theorem presPackPath :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29]
      symPackPath.res.st.regs = true := rfl

/-- 128-bit division by `m ∈ [1, 2^32)` in two 64-by-32 steps. -/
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

theorem pack_path_run {im : Image} {base : Word}
    (hcPP : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) hlp_pack_path)
    (hc64 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64)
    (hcHi : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) hlp_emit_var_hi)
    (hcLo : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 5))) hlp_emit_var_lo)
    (hcRet : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 10))) [W_RET_T6])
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
    ∃ t steps cyc, steps ≤ 43 ∧ cyc ≤ 58 ∧ Steps im s steps cyc t ∧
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
  -- Evaluate the 128-bit division results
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
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR) := by
    simp only [hu, SymState.toState_pc, symPackPath.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_PACK_PATH)) _ _ (by decide)
  have hbuf1 : BitBuf u P N :=
    hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide))
      hmem1 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)
  -- Fall through into emit_pair
  have hq1_mod_lt : (BitVec.ofNat 64 (q1 % 2 ^ wh)).toNat < 2 ^ wh := by
    rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity))
      (Nat.pow_lt_pow_right (by decide) (by omega : wh < 64)))]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨t, k2, hk2, hst2, htpc, hreg2, hmem2, hbuf2⟩ :=
    emit_pair_run hc64 hcHi hcLo hcRet u hupc P N wh hbuf1 hwh1 (by omega)
      (by omega) (BitVec.ofNat 64 q0) (BitVec.ofNat 64 (q1 % 2 ^ wh)) hq1_mod_lt
      hu10 hu11 hu12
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
  refine ⟨t, 25 + k2, 40 + k2, by omega, by omega,
    (Steps.of_eq hst1 (by simp [symPackPath.res]) (by simp [symPackPath.res])).trans hst2,
    by rw [htpc, hreg1 .x31 (by decide)],
    hreg1.trans hreg2 (by decide) (by decide),
    by rw [hreg2 .x13 (by decide), hu13],
    ?_, ?_, hbuf2⟩
  · rw [hmem2 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold S_BYTES; omega)]
    exact hudig
  · refine (hmem1.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ha _ (by simp))).trans (hmem2.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      exact ha _ (by simp)))

/-! ### Helper `muladd_limbs32` (`hlp_muladd_pre ++ hlp_muladd_loop ++ [W_RET_T6]` at `927..942`) -/

/-- 38 32-bit limbs stored at `0x1800 + 8*i` (`i < 38`). -/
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
    (hcPre : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD)) hlp_muladd_pre)
    (hcLoop : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_MULADD + 5))) hlp_muladd_loop)
    (hcRet : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_MULADD + 14))) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_MULADD))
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
    (symMulAddPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_MULADD)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved presMulAddPre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * (IDX_MULADD + 5)) := by
    simp only [hu, SymState.toState_pc, symMulAddPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_MULADD)) _ _ (by decide)
  obtain ⟨v, hst2, hvpc, hreg2, hmem2, hlimbs2⟩ :=
    muladd_loop_run hcLoop D hD 37 0 (by decide) ls hls.1 hls.2.1 c hc_lt u hupc
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval, hx11])
      (by rw [hreg1 .x10 (by decide), hx10])
      (fun i hi => by rw [hmem1]; simpa using hls.2.2 i hi)
  have hvpc' : v.pc = base + BitVec.ofNat 64 (4 * (IDX_MULADD + 14)) := by
    rw [hvpc, BitVec.add_assoc, bv_ofNat_add]; rfl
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

/-! ============================================================================
    SECTION 4: Stages 0–3 (Salt, Chains, Carries, Path Stream & Small Digits)
    ============================================================================ -/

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

/-- Bundle of helper `CodeAt` slices extracted once from `CodeAt im base packCodeImpl`. -/
structure HelpersAt (im : Image) (base : Word) : Prop where
  packPairPre  : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PAIR)) hlp_pack_pair_pre
  packPairCall : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_PAIR + 1))) hlp_pack_pair_call
  packPairPost : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_PAIR + 2))) hlp_pack_pair_post
  packSlotPre  : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_SLOT)) hlp_pack_slot_pre
  ctzCheck     : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7))) hlp_ctz_check
  ctzDec       : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 9))) hlp_ctz_dec
  ctzJmp       : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 11))) hlp_ctz_jmp
  packPath     : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) hlp_pack_path
  emit64       : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64
  emitVarHi    : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) hlp_emit_var_hi
  emitVarLo    : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 5))) hlp_emit_var_lo
  emitRet      : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_EMIT_VAR + 10))) [W_RET_T6]
  horner4      : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_HORNER4)) hlp_horner4
  mulAddPre    : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD)) hlp_muladd_pre
  mulAddLoop   : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_MULADD + 5))) hlp_muladd_loop
  mulAddRet    : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_MULADD + 14))) [W_RET_T6]

theorem CodeAt.split {im : Image} {base : Word} {off len : Nat} {a b : List (BitVec 32)}
    (h : CodeAt im (base + BitVec.ofNat 64 (4 * off)) (a ++ b)) (hlen : a.length = len) :
    CodeAt im (base + BitVec.ofNat 64 (4 * off)) a ∧
    CodeAt im (base + BitVec.ofNat 64 (4 * (off + len))) b :=
  ⟨CodeAt.append_left h, CodeAt.of_eq_pc (CodeAt.append_right h) (by rw [hlen]; exact pc_add_off base off len)⟩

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
    (h : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PAIR)) seg6) : HelpersAt im base := by
  unfold seg6 at h
  obtain ⟨p15, h16⟩ := CodeAt.split h   (len := 96) rfl
  obtain ⟨p14, h15⟩ := CodeAt.split p15 (len := 87) rfl
  obtain ⟨p13, h14⟩ := CodeAt.split p14 (len := 82) rfl
  obtain ⟨p12, h13⟩ := CodeAt.split p13 (len := 60) rfl
  obtain ⟨p11, h12⟩ := CodeAt.split p12 (len := 59) rfl
  obtain ⟨p10, h11⟩ := CodeAt.split p11 (len := 54) rfl
  obtain ⟨p9,  h10⟩ := CodeAt.split p10 (len := 49) rfl
  obtain ⟨p8,  h9⟩  := CodeAt.split p9  (len := 42) rfl
  obtain ⟨p7,  h8⟩  := CodeAt.split p8  (len := 17) rfl
  obtain ⟨p6,  h7⟩  := CodeAt.split p7  (len := 16) rfl
  obtain ⟨p5,  h6⟩  := CodeAt.split p6  (len := 14) rfl
  obtain ⟨p4,  h5⟩  := CodeAt.split p5  (len := 12) rfl
  obtain ⟨p3,  h4⟩  := CodeAt.split p4  (len := 5)  rfl
  obtain ⟨p2,  h3⟩  := CodeAt.split p3  (len := 2)  rfl
  obtain ⟨h1,  h2⟩  := CodeAt.split p2  (len := 1)  rfl
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-! ### Helpers `pack_slot1`, `pack_pair`, and `horner4` -/

shrincs_block symPackPairPre := symRun {} hlp_pack_pair_pre 0x1000#64 4
private theorem indepPackPairPre : allPcIndep hlp_pack_pair_pre = true := rfl
private theorem presPackPairPre : regFilePreserved [] symPackPairPre.res.st.regs = true := rfl

shrincs_block symPackPairPost := symRun {} hlp_pack_pair_post 0x1000#64 6
private theorem indepPackPairPost : allPcIndep hlp_pack_pair_post = true := rfl
private theorem presPackPairPost : regFilePreserved [.x5, .x31] symPackPairPost.res.st.regs = true := rfl

shrincs_block symPackSlotPre := symRun {} hlp_pack_slot_pre 0x1000#64 12
private theorem indepPackSlotPre : allPcIndep hlp_pack_slot_pre = true := rfl
private theorem presPackSlotPre : regFilePreserved [.x10, .x11, .x12, .x28] symPackSlotPre.res.st.regs = true := rfl

shrincs_block symCtzCheck := symRun {} hlp_ctz_check 0x1000#64 4
private theorem indepCtzCheck : allPcIndep hlp_ctz_check = true := rfl
private theorem presCtzCheck : regFilePreserved [.x29] symCtzCheck.res.st.regs = true := rfl

shrincs_block symCtzDec := symRun {} hlp_ctz_dec 0x1000#64 4
private theorem indepCtzDec : allPcIndep hlp_ctz_dec = true := rfl
private theorem presCtzDec : regFilePreserved [.x11, .x28] symCtzDec.res.st.regs = true := rfl

private theorem decode_ctz_jmp :
    decodeInstruction 0xff1ff06f#32 = some (.base (.JAL .x0 (0x1ffff0#21))) := rfl

theorem ctz_run {im : Image} {base : Word} (hlp : HelpersAt im base) :
    ∀ (b v wh : Nat) (hb : b ≤ wh) (hv : v < 2 ^ 64)
      (hdvd : 2 ^ b ∣ v) (hodd : (v / 2 ^ b) % 2 = 1) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7)) →
      s.getReg .x28 = BitVec.ofNat 64 v →
      s.getReg .x11 = BitVec.ofNat 64 wh →
      ∃ t, Steps im s (5 * b + 2) (5 * b + 2) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PATH) ∧
        RegsPreserved [.x11, .x28, .x29] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 (wh - b) ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro b
  induction b with
  | zero =>
    intro v wh _ hv _ hodd s hpc hx28 hx11
    simp only [pow_zero, Nat.div_one] at hodd
    have hst := symRun_reloc symCtzCheck indepCtzCheck hlp.ctzCheck s hpc
      (by simp [Result.obligs, symCtzCheck.res, Oblig.all])
    set t := symCtzCheck.res.st.toState s
      (symCtzCheck.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7))) - 0x1000#64)) with ht
    have hand1 : (BitVec.ofNat 64 v &&& 1#64) = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hv, show (1#64 : Word).toNat = 1 from rfl,
        Nat.and_one_is_mod, hodd]
    have hne : (BitVec.ofNat 64 v &&& 1#64 != 0#64) = true := by rw [hand1]; rfl
    refine ⟨t, Steps.of_eq hst (by simp [symCtzCheck.res]) (by simp [symCtzCheck.res]),
      by simp only [ht, SymState.toState_pc, symCtzCheck.res, E.eval, BinOp.eval, CmpOp.eval,
           hx28, hne, ↓reduceIte]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7))) _ _ (by decide),
      (SymState.regsPreserved presCtzCheck s _).mono (by decide),
      by rw [SymState.regsPreserved presCtzCheck s _ .x11 (by decide), hx11]; simp,
      SymState.memEq_of_nil rfl s _⟩
  | succ b' ih =>
    intro v wh hb hv hdvd hodd s hpc hx28 hx11
    have hv_even : v % 2 = 0 := by
      have h2 : 2 ∣ v := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero b')) hdvd
      exact Nat.mod_eq_zero_of_dvd h2
    have hst1 := symRun_reloc symCtzCheck indepCtzCheck hlp.ctzCheck s hpc
      (by simp [Result.obligs, symCtzCheck.res, Oblig.all])
    set u1 := symCtzCheck.res.st.toState s
      (symCtzCheck.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7))) - 0x1000#64)) with hu1
    have hreg1 : RegsPreserved [.x29] s u1 := SymState.regsPreserved presCtzCheck s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hand0 : (BitVec.ofNat 64 v &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hv, show (1#64 : Word).toNat = 1 from rfl,
        Nat.and_one_is_mod, hv_even]; rfl
    have hne : (BitVec.ofNat 64 v &&& 1#64 != 0#64) = false := by rw [hand0]; rfl
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 9)) := by
      simp only [hu1, SymState.toState_pc, symCtzCheck.res, E.eval, BinOp.eval, CmpOp.eval,
        hx28, hne, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7))) _ _ (by decide)
    have hst2 := symRun_reloc symCtzDec indepCtzDec hlp.ctzDec u1 hu1pc
      (by simp [Result.obligs, symCtzDec.res, Oblig.all])
    set u2 := symCtzDec.res.st.toState u1
      (symCtzDec.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 9))) - 0x1000#64)) with hu2
    have hreg2 : RegsPreserved [.x11, .x28] u1 u2 := SymState.regsPreserved presCtzDec u1 _
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 11)) := by
      simp only [hu2, SymState.toState_pc, symCtzDec.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 9))) _ _ (by decide)
    have hst3 := Steps.of_j (by rw [hlp.ctzJmp.fetch u2 hu2pc, decode_ctz_jmp])
    set u3 := u2.setPC (u2.pc + signExtend21 (0x1ffff0#21)) with hu3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7)) := by
      rw [hu3]; dsimp only [MachineState.setPC]; rw [hu2pc, BitVec.add_assoc]; rfl
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (v / 2) := by
      rw [hu3, MachineState.getReg_setPC]
      simp only [hu2, SymState.toState_getReg, symCtzDec.res, RegFile.get, E.eval, BinOp.eval,
        hreg1 .x28 (by decide), hx28]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, show (1#64 : Word).toNat % 64 = 1 from rfl,
        Nat.shiftRight_eq_div_pow, pow_one, bv_ofNat_toNat_of_lt hv,
        bv_ofNat_toNat_of_lt (by omega : v / 2 < 2 ^ 64)]
    have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (wh - 1) := by
      rw [hu3, MachineState.getReg_setPC]
      simp only [hu2, SymState.toState_getReg, symCtzDec.res, RegFile.get, E.eval, BinOp.eval,
        hreg1 .x11 (by decide), hx11]
      have hwh1 : wh = (wh - 1) + 1 := by omega
      conv_lhs => rw [hwh1, show BitVec.ofNat 64 ((wh - 1) + 1) = BitVec.ofNat 64 (wh - 1) + 1#64 from by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
        BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]
    have hdvd' : 2 ^ b' ∣ v / 2 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [pow_succ, Nat.mul_assoc] at hq
      exact ⟨q, by rw [hq, ← Nat.mul_assoc, Nat.mul_comm (2 ^ b') 2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]⟩
    have hodd' : (v / 2 / 2 ^ b') % 2 = 1 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hodd
    obtain ⟨t, hst_tail, htpc, hreg_tail, ht11, hmem_tail⟩ :=
      ih (v / 2) (wh - 1) (by omega) (by omega) hdvd' hodd' u3 hu3pc hu3_28 hu3_11
    have hreg_step : RegsPreserved [.x11, .x28, .x29] s u3 :=
      (hreg1.trans hreg2 (by decide) (by decide)).trans (setPC_regsPreserved _ u2 _)
        (fun _ h => h) (fun _ h => h)
    refine ⟨t, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst_tail)
        (by simp [symCtzCheck.res, symCtzDec.res]; omega)
        (by simp [symCtzCheck.res, symCtzDec.res]; omega),
      htpc, hreg_step.trans hreg_tail (fun _ h => h) (fun _ h => h),
      by rw [ht11]; congr 1; omega,
      fun a => (hmem_tail a).trans (by rw [hu3, MachineState.getMem_setPC, hmem2 a, hmem1 a])⟩

theorem pack_slot1_run {im : Image} {base : Word} (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_SLOT))
    (P N : Nat) (hbuf : BitBuf s P N)
    (j m b k : Nat) (hj : j < 36) (hm1 : 1 ≤ m) (hm2 : m < 1024) (hb : b ≤ 9)
    (hdvd : 2 ^ b ∣ m) (hodd : (m / 2 ^ b) % 2 = 1) (hk : k < 36)
    (hPW : P + (64 + (56 - b)) ≤ 22032)
    (nd : Node) (hnd : InMerkle nd) (hnode : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd)
    (hx5 : (s.getReg .x5).toNat % 2 ^ 16 = encSlot m k)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64) :
    ∃ t steps cyc, steps ≤ 97 ∧ cyc ≤ 112 ∧ Steps im s steps cyc t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29] s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + (56 - b))) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8)] s t ∧
      BitBuf t (P + (64 + (56 - b))) (N + (nd.toNat / m % 2 ^ (64 + (56 - b))) * 2 ^ P) := by
  have hst1 := symRun_reloc symPackSlotPre indepPackSlotPre hlp.packSlotPre s hpc
    (by simp [Result.obligs, symPackSlotPre.res, Oblig.all])
  set u := symPackSlotPre.res.st.toState s
    (symPackSlotPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_PACK_SLOT)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x10, .x11, .x12, .x28] s u := SymState.regsPreserved presPackSlotPre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_SLOT + 7)) := by
    simp only [hu, SymState.toState_pc, symPackSlotPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_PACK_SLOT)) _ _ (by decide)
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 m := by
    simp only [hu, SymState.toState_getReg, symPackSlotPre.res, RegFile.get, E.eval, BinOp.eval]
    have h := bv_and_of_mod hx5 (m := 10) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (2 ^ 10 - 1) = 0x3ff#64 from rfl] at h
    rw [h]; congr 1; unfold encSlot; omega
  have hu12 : u.getReg .x12 = BitVec.ofNat 64 (8 * (143 + k)) := by
    simp only [hu, SymState.toState_getReg, symPackSlotPre.res, RegFile.get, E.eval, BinOp.eval,
      show (10#64 : Word).toNat % 64 = 10 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
    have h := bv_shr_and_of_mod hx5 (k := 10) (m := 6) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (2 ^ 6 - 1) = 0x3f#64 from rfl] at h
    rw [h, show encSlot m k / 2 ^ 10 % 2 ^ 6 = k by unfold encSlot; omega,
      show (143#64 : Word) = BitVec.ofNat 64 143 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : k + 143 < 2 ^ 64),
      Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt (by omega : 8 * (143 + k) < 2 ^ 64)]
    omega
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 56 := by
    simp [hu, symPackSlotPre.res, RegFile.get, E.eval]
  have hu28 : u.getReg .x28 = BitVec.ofNat 64 m := by
    simp only [hu, SymState.toState_getReg, symPackSlotPre.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.add_zero]
    have h := bv_and_of_mod hx5 (m := 10) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (2 ^ 10 - 1) = 0x3ff#64 from rfl] at h
    rw [h]; congr 1; unfold encSlot; omega
  obtain ⟨v, hst2, hvpc, hreg2, hv11, hmem2⟩ :=
    ctz_run hlp b m 56 (by omega) (by omega) hdvd hodd u hupc hu28 hu11
  have hmem_v : ∀ a, v.getMem a = s.getMem a := fun a => (hmem2 a).trans (hmem1 a)
  have hreg_v : RegsPreserved [.x10, .x11, .x12, .x28, .x29] s v :=
    hreg1.trans hreg2 (by decide) (by decide)
  obtain ⟨t, st_pp, cyc_pp, hst_pp_le, hcyc_pp_le, hst3, htpc, hreg3, ht13, htdig, hmem3, hbuf3⟩ :=
    pack_path_run hlp.packPath hlp.emit64 hlp.emitVarHi hlp.emitVarLo hlp.emitRet v hvpc
      P N (hbuf.of_frame (rs := []) (hreg_v .x15 (by decide)) (hreg_v .x16 (by decide))
        (hreg_v .x17 (by decide)) (fun a _ => hmem_v a) (fun _ h => by cases h))
      j m (56 - b) k hj hm1 (by omega) (by omega) (by omega) hk hPW nd hnd
      (hnode.of_memEqOutside (ranges := []) (fun a _ => hmem_v a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      (by rw [hreg2 .x10 (by decide), hu10]) hv11
      (by rw [hreg2 .x12 (by decide), hu12])
      (by rw [hreg_v .x13 (by decide), hx13])
      (by rw [hreg_v .x14 (by decide), hx14])
  refine ⟨t, 7 + (5 * b + 2) + st_pp, 7 + (5 * b + 2) + cyc_pp, by omega, by omega,
    ((Steps.of_eq hst1 (by simp [symPackSlotPre.res]) (by simp [symPackSlotPre.res])).trans hst2).trans hst3,
    by rw [htpc, hreg_v .x31 (by decide)],
    hreg_v.trans hreg3 (by decide) (fun _ h => h),
    ht13, htdig, fun a ha => (hmem3 a ha).trans (hmem_v a), hbuf3⟩

theorem pack_pair_run {im : Image} {base : Word} (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PAIR))
    (P N : Nat) (hbuf : BitBuf s P N)
    (j : Nat) (hj : j + 1 < 36)
    (m0 b0 k0 m1 b1 k1 : Nat)
    (hm0_1 : 1 ≤ m0) (hm0_2 : m0 < 1024) (hb0 : b0 ≤ 9) (hdvd0 : 2 ^ b0 ∣ m0) (hodd0 : (m0 / 2 ^ b0) % 2 = 1) (hk0 : k0 < 36)
    (hm1_1 : 1 ≤ m1) (hm1_2 : m1 < 1024) (hb1 : b1 ≤ 9) (hdvd1 : 2 ^ b1 ∣ m1) (hodd1 : (m1 / 2 ^ b1) % 2 = 1) (hk1 : k1 < 36)
    (hkne : k0 ≠ k1)
    (hPW : P + (64 + (56 - b0)) + (64 + (56 - b1)) ≤ 22032)
    (nd0 nd1 : Node) (hnd0 : InMerkle nd0) (hnd1 : InMerkle nd1)
    (hnode0 : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd0)
    (hnode1 : NodeAt s (BitVec.ofNat 64 (mnodeA (j + 1))) nd1)
    (hx5 : (s.getReg .x5).toNat % 2 ^ 32 = encPair m0 k0 m1 k1)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64) :
    ∃ t steps cyc, steps ≤ 199 ∧ cyc ≤ 229 ∧ Steps im s steps cyc t ∧
      t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29, .x31] s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 2)) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k0))) =
        BitVec.ofNat 64 (nd0.toNat / m0 / 2 ^ (64 + (56 - b0))) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k1))) =
        BitVec.ofNat 64 (nd1.toNat / m1 / 2 ^ (64 + (56 - b1))) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828),
        (0x1a20 + 8 * (143 + k0), 0x1a20 + 8 * (143 + k0) + 8),
        (0x1a20 + 8 * (143 + k1), 0x1a20 + 8 * (143 + k1) + 8)] s t ∧
      BitBuf t (P + (64 + (56 - b0)) + (64 + (56 - b1)))
        (N + (nd0.toNat / m0 % 2 ^ (64 + (56 - b0))) * 2 ^ P +
          (nd1.toNat / m1 % 2 ^ (64 + (56 - b1))) * 2 ^ (P + (64 + (56 - b0)))) := by
  have hspill_eq : (0x1a20#64 : Word) + 0xfffffffffffffe00#64 = 0x1820#64 := rfl
  -- 1. sd x5, -512(x14)
  have hobl1 : symPackPairPre.res.obligs s := by
    simp only [Result.obligs, symPackPairPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx14, hspill_eq]
    decide
  have hst1 := symRun_reloc symPackPairPre indepPackPairPre hlp.packPairPre s hpc hobl1
  set u1 := symPackPairPre.res.st.toState s
    (symPackPairPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_PACK_PAIR)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [] s u1 := SymState.regsPreserved presPackPairPre s _
  have hmem1 : MemEqOutside [(0x1820, 0x1828)] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1820, 0x1828) (by simp)
    simp only [symPackPairPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, hx14, hspill_eq] at this; change a.toNat = 0x1820 at this; omega
  have hu1_spill : u1.getMem 0x1820#64 = s.getReg .x5 := by
    rw [hu1, SymState.toState_getMem]
    dsimp only [symPackPairPre.res, memEval, Addr.eval, E.eval]
    exact if_pos (by rw [hx14, hspill_eq])
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_PAIR + 1)) := by
    simp only [hu1, SymState.toState_pc, symPackPairPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_PACK_PAIR)) _ _ (by decide)
  -- 2. jal x31, IDX_PACK_SLOT
  have hst2 := step_callAt (cur := IDX_PACK_PAIR + 1) (tgt := IDX_PACK_SLOT)
    (by decide) (by decide) hlp.packPairCall u1 hu1pc
  set u2 := (u1.setReg .x31 (base + BitVec.ofNat 64 (4 * (IDX_PACK_PAIR + 2)))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_PACK_SLOT)) with hu2
  have hreg2 : RegsPreserved [.x31] u1 u2 :=
    (setReg_regsPreserved (by decide) u1 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hmem2 : ∀ a, u2.getMem a = u1.getMem a := fun _ => rfl
  -- 3. pack_slot1 for slot 0
  have hx5_lo : (u2.getReg .x5).toNat % 2 ^ 16 = encSlot m0 k0 := by
    rw [hreg2 .x5 (by decide), hreg1 .x5 (by decide)]
    have h1 := Nat.mod_mod_of_dvd (s.getReg .x5).toNat (by decide : 2 ^ 16 ∣ 2 ^ 32)
    rw [← h1, hx5]; unfold encPair encSlot; omega
  have hbuf_u2 : BitBuf u2 P N :=
    (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; omega)).of_frame
      (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
      (fun a _ => hmem2 a) (fun _ h => by cases h)
  have hnode0_u2 : NodeAt u2 (BitVec.ofNat 64 (mnodeA j)) nd0 :=
    (hnode0.of_memEqOutside hmem1
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)).of_memEqOutside
      (ranges := []) (fun a _ => hmem2 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨u3, st3, cyc3, hst3_le, hcyc3_le, hst3, hu3pc, hreg3, hu3_13, hu3_dig0, hmem3, hbuf3⟩ :=
    pack_slot1_run hlp u2 rfl P N hbuf_u2 j m0 b0 k0 (by omega) hm0_1 hm0_2 hb0 hdvd0 hodd0 hk0
      (by omega) nd0 hnd0 hnode0_u2 hx5_lo
      (by rw [hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13])
      (by rw [hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14])
  have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_PAIR + 2)) := by
    rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hlp.packPairPost (by decide) (IDX_PACK_PAIR + 2) (by decide)
  have hu3_14 : u3.getReg .x14 = 0x1a20#64 := by
    rw [hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14]
  have hu3_spill : u3.getMem 0x1820#64 = s.getReg .x5 := by
    rw [hmem3 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · right; change 80 + S_BYTES ≤ 0x1820; unfold S_BYTES; decide
      · left; change 0x1820 < 0x1a20 + 8 * (143 + k0); omega), hmem2, hu1_spill]
  -- 4. ld x5, -512(x14); srli x5, x5, 16; addi x31, x30, 0
  have hobl4 : symPackPairPost.res.obligs u3 := by
    simp only [Result.obligs, symPackPairPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu3_14, hspill_eq]
    decide
  have hst4 := symRun_reloc symPackPairPost indepPackPairPost hlp.packPairPost u3 hu3pc' hobl4
  set u4 := symPackPairPost.res.st.toState u3
    (symPackPairPost.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * (IDX_PACK_PAIR + 2))) - 0x1000#64)) with hu4
  have hreg4 : RegsPreserved [.x5, .x31] u3 u4 := SymState.regsPreserved presPackPairPost u3 _
  have hmem4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_SLOT) := by
    simp only [hu4, SymState.toState_pc, symPackPairPost.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (IDX_PACK_PAIR + 2))) _ _ (by decide)
  have hu4_5 : (u4.getReg .x5).toNat % 2 ^ 16 = encSlot m1 k1 := by
    simp only [hu4, SymState.toState_getReg, symPackPairPost.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu3_14, hspill_eq, hu3_spill,
      show (16#64 : Word).toNat % 64 = 16 from rfl]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hsplit : (s.getReg .x5).toNat = encPair m0 k0 m1 k1 + 2 ^ 16 * (2 ^ 16 * ((s.getReg .x5).toNat / 2 ^ 32)) := by
      have hdiv : (s.getReg .x5).toNat = encPair m0 k0 m1 k1 + 2 ^ 32 * ((s.getReg .x5).toNat / 2 ^ 32) := by
        have := Nat.mod_add_div (s.getReg .x5).toNat (2 ^ 32); omega
      generalize (s.getReg .x5).toNat / 2 ^ 32 = q at hdiv ⊢
      rw [hdiv, show (2 : Nat) ^ 32 = 2 ^ 16 * 2 ^ 16 from by decide]; ring
    rw [hsplit, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
    unfold encPair encSlot; omega
  have hu4_31 : u4.getReg .x31 = s.getReg .x30 := by
    simp only [hu4, SymState.toState_getReg, symPackPairPost.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.add_zero]
    rw [hreg3 .x30 (by decide), hreg2 .x30 (by decide), hreg1 .x30 (by decide)]
  -- 5. pack_slot1 for slot 1
  have hmem04 : MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828),
      (0x1a20 + 8 * (143 + k0), 0x1a20 + 8 * (143 + k0) + 8)] s u4 := fun a ha => by
    rw [hmem4 a,
      hmem3 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · exact ha _ (by simp)),
      hmem2 a,
      hmem1 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp))]
  have hnode1_u4 : NodeAt u4 (BitVec.ofNat 64 (mnodeA (j + 1))) nd1 :=
    hnode1.of_memEqOutside hmem04
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; (try unfold S_BYTES); omega))
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have ha : (BitVec.ofNat 64 (mnodeA (j + 1)) + 8#64).toNat = mnodeA (j + 1) + 8 := by
          rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
        rcases hr with rfl | rfl | rfl <;> (right; rw [ha]; unfold mnodeA; (try unfold S_BYTES); omega))
      (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have ha : (BitVec.ofNat 64 (mnodeA (j + 1)) + 16#64).toNat = mnodeA (j + 1) + 16 := by
          rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
        rcases hr with rfl | rfl | rfl <;> (right; rw [ha]; unfold mnodeA; (try unfold S_BYTES); omega))
  obtain ⟨t, st5, cyc5, hst5_le, hcyc5_le, hst5, htpc, hreg5, ht13, htdig1, hmem5, hbuf5⟩ :=
    pack_slot1_run hlp u4 hu4pc (P + (64 + (56 - b0))) (N + (nd0.toNat / m0 % 2 ^ (64 + (56 - b0))) * 2 ^ P)
      (hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide))
        (hreg4 .x17 (by decide)) (fun a _ => hmem4 a) (fun _ h => by cases h))
      (j + 1) m1 b1 k1 hj hm1_1 hm1_2 hb1 hdvd1 hodd1 hk1 hPW nd1 hnd1 hnode1_u4 hu4_5
      (by rw [hreg4 .x13 (by decide), hu3_13])
      (by rw [hreg4 .x14 (by decide), hu3_14])
  have hdig0_t : t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k0))) =
      BitVec.ofNat 64 (nd0.toNat / m0 / 2 ^ (64 + (56 - b0))) := by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k0))).toNat = 0x1a20 + 8 * (143 + k0) :=
      bv_ofNat_toNat_of_lt (by omega)
    rw [hmem5 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · right; rw [ha]; unfold S_BYTES; omega
      · rw [ha]; omega), hmem4, hu3_dig0]
  have hreg12 : RegsPreserved [.x31] s u2 := hreg1.trans hreg2 (by decide) (by decide)
  have hreg13 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29, .x31] s u3 :=
    hreg12.trans hreg3 (by decide) (by decide)
  have hreg_all : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29, .x31] s t :=
    (hreg13.trans hreg4 (fun _ h => h) (by decide)).trans hreg5 (fun _ h => h) (by decide)
  have hmem_all : MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828),
      (0x1a20 + 8 * (143 + k0), 0x1a20 + 8 * (143 + k0) + 8),
      (0x1a20 + 8 * (143 + k1), 0x1a20 + 8 * (143 + k1) + 8)] s t :=
    (hmem04.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact ha _ (by simp))).trans
    (hmem5.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ha _ (by simp)))
  refine ⟨t, 1 + 1 + st3 + 3 + st5, 1 + 1 + cyc3 + 3 + cyc5, by omega, by omega,
    ((((Steps.of_eq hst1 (by simp [symPackPairPre.res]) (by simp [symPackPairPre.res])).trans hst2).trans hst3).trans
      (Steps.of_eq hst4 (by simp [symPackPairPost.res]) (by simp [symPackPairPost.res]))).trans hst5,
    by rw [htpc, hu4_31], hreg_all, ht13, hdig0_t, htdig1, hmem_all, hbuf5⟩

shrincs_block symHorner4 := symRun {} hlp_horner4 0x1000#64 32
private theorem indepHorner4 : allPcIndep hlp_horner4 = true := rfl
private theorem presHorner4 :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x31] symHorner4.res.st.regs = true := rfl

private theorem horner4_arith (r0 r1 r2 r3 d0 d1 d2 d3 : Nat) :
    (((d3 * r2 + d2) * r1 + d1) * r0 + d0 =
      FracCodec.encode [r0, r1, r2, r3] [d0, d1, d2, d3]) ∧
    (((r2 * r1) * r0) * r3 = [r0, r1, r2, r3].prod) := by
  simp only [FracCodec.encode, List.prod_cons, List.prod_nil]
  constructor <;> ring

theorem horner4_run {im : Image} {base : Word} (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_HORNER4))
    (ls : List Nat) (hls : Limbs38At s ls)
    (st : Nat) (hst : st + 4 ≤ 179)
    (r0 r1 r2 r3 d0 d1 d2 d3 : Nat)
    (hr0 : r0 < 256) (hr1 : r1 < 256) (hr2 : r2 < 256) (hr3 : r3 < 256)
    (hval : FracCodec.valid [r0, r1, r2, r3] [d0, d1, d2, d3] = true)
    (hfit : FracCodec.ofLimbs ls * [r0, r1, r2, r3].prod +
      FracCodec.encode [r0, r1, r2, r3] [d0, d1, d2, d3] < 2 ^ 1216)
    (hx5 : (s.getReg .x5).toNat % 2 ^ 32 = encQuad [r0, r1, r2, r3])
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st))
    (hd0 : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * st)) = BitVec.ofNat 64 d0)
    (hd1 : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (st + 1))) = BitVec.ofNat 64 d1)
    (hd2 : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (st + 2))) = BitVec.ofNat 64 d2)
    (hd3 : s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (st + 3))) = BitVec.ofNat 64 d3) :
    ∃ t ls', Steps im s 370 502 t ∧
      t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x31] s t ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st - 32) ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * [r0, r1, r2, r3].prod +
        FracCodec.encode [r0, r1, r2, r3] [d0, d1, d2, d3] := by
  have ha0 : (BitVec.ofNat 64 (0x1a20 + 8 * st)).toNat = 0x1a20 + 8 * st := bv_ofNat_toNat_of_lt (by omega)
  have ha8_eq : BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 1)) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  have ha16_eq : BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 2)) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; congr 1
  have ha24_eq : BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 3)) := by
    rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]; congr 1
  have ha8 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 8#64).toNat = 0x1a20 + 8 * (st + 1) := by
    rw [ha8_eq]; exact bv_ofNat_toNat_of_lt (by omega)
  have ha16 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 16#64).toNat = 0x1a20 + 8 * (st + 2) := by
    rw [ha16_eq]; exact bv_ofNat_toNat_of_lt (by omega)
  have ha24 : (BitVec.ofNat 64 (0x1a20 + 8 * st) + 24#64).toNat = 0x1a20 + 8 * (st + 3) := by
    rw [ha24_eq]; exact bv_ofNat_toNat_of_lt (by omega)
  have hobl1 : symHorner4.res.obligs s := by
    simp only [Result.obligs, symHorner4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hx12, BitVec.add_zero, and_true]
    exact ⟨accessValid_of_nat _ 8 (by rw [ha0]; unfold MEMORY_BYTES; omega) (by rw [ha0]; omega),
      accessValid_of_nat _ 8 (by rw [ha8]; unfold MEMORY_BYTES; omega) (by rw [ha8]; omega),
      accessValid_of_nat _ 8 (by rw [ha16]; unfold MEMORY_BYTES; omega) (by rw [ha16]; omega),
      accessValid_of_nat _ 8 (by rw [ha24]; unfold MEMORY_BYTES; omega) (by rw [ha24]; omega)⟩
  have hst1 := symRun_reloc symHorner4 indepHorner4 hlp.horner4 s hpc hobl1
  set u := symHorner4.res.st.toState s
    (symHorner4.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_HORNER4)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x31] s u :=
    SymState.regsPreserved presHorner4 s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * IDX_MULADD) := by
    simp only [hu, SymState.toState_pc, symHorner4.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_HORNER4)) _ _ (by decide)
  have hb0_eq : (s.getReg .x5) &&& 0xff#64 = BitVec.ofNat 64 r0 := by
    have h := bv_and_of_mod hx5 (m := 8) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (2 ^ 8 - 1) = 0xff#64 from rfl] at h
    rw [h]; congr 1; unfold encQuad; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  have hb1_eq : ((s.getReg .x5) >>> 8) &&& 0xff#64 = BitVec.ofNat 64 r1 := by
    have h := bv_shr_and_of_mod hx5 (k := 8) (m := 8) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (2 ^ 8 - 1) = 0xff#64 from rfl] at h
    rw [h]; congr 1; unfold encQuad; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  have hb2_eq : ((s.getReg .x5) >>> 16) &&& 0xff#64 = BitVec.ofNat 64 r2 := by
    have h := bv_shr_and_of_mod hx5 (k := 16) (m := 8) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (2 ^ 8 - 1) = 0xff#64 from rfl] at h
    rw [h]; congr 1; unfold encQuad; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  have hb3_eq : ((s.getReg .x5) >>> 24) &&& 0xff#64 = BitVec.ofNat 64 r3 := by
    have h := bv_shr_and_of_mod hx5 (k := 24) (m := 8) (by decide) (by decide)
    rw [show BitVec.ofNat 64 (2 ^ 8 - 1) = 0xff#64 from rfl] at h
    rw [h]; congr 1; unfold encQuad; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  obtain ⟨henc_ar, hprod_ar⟩ := horner4_arith r0 r1 r2 r3 d0 d1 d2 d3
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 [r0, r1, r2, r3].prod := by
    simp only [hu, SymState.toState_getReg, symHorner4.res, RegFile.get, E.eval, BinOp.eval,
      show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (8#64 : Word).toNat % 64 = 8 from rfl,
      show (24#64 : Word).toNat % 64 = 24 from rfl,
      hb0_eq, hb1_eq, hb2_eq, hb3_eq, ← BitVec.ofNat_mul]
    exact congrArg (BitVec.ofNat 64) hprod_ar
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 (FracCodec.encode [r0, r1, r2, r3] [d0, d1, d2, d3]) := by
    simp only [hu, SymState.toState_getReg, symHorner4.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hx12, BitVec.add_zero, ha8_eq, ha16_eq, ha24_eq,
      hd0, hd1, hd2, hd3,
      show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (8#64 : Word).toNat % 64 = 8 from rfl,
      hb0_eq, hb1_eq, hb2_eq, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) henc_ar
  have hu12 : u.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st - 32) := by
    simp only [hu, SymState.toState_getReg, symHorner4.res, RegFile.get, E.eval, BinOp.eval, hx12]
    have hsplit : 0x1a20 + 8 * st = (0x1a20 + 8 * st - 32) + 32 := by omega
    conv_lhs => rw [hsplit, show BitVec.ofNat 64 ((0x1a20 + 8 * st - 32) + 32) =
      BitVec.ofNat 64 (0x1a20 + 8 * st - 32) + 32#64 from by
        rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add],
      BitVec.add_assoc, show (32#64 : Word) + 0xffffffffffffffe0#64 = 0#64 from rfl, BitVec.add_zero]
  have hu31 : u.getReg .x31 = s.getReg .x30 := by
    simp only [hu, SymState.toState_getReg, symHorner4.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.add_zero]
  have hprod_le : [r0, r1, r2, r3].prod ≤ 2 ^ 32 := by
    simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
    have h1 : r0 * r1 ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    have h2 : r2 * r3 ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
    have h3 : r0 * r1 * (r2 * r3) ≤ (255 * 255) * (255 * 255) := Nat.mul_le_mul h1 h2
    calc r0 * (r1 * (r2 * r3)) = r0 * r1 * (r2 * r3) := by ring
      _ ≤ (255 * 255) * (255 * 255) := h3
      _ ≤ 2 ^ 32 := by decide
  have henc_lt : FracCodec.encode [r0, r1, r2, r3] [d0, d1, d2, d3] < 2 ^ 32 :=
    lt_of_lt_of_le (FracCodec.encode_lt hval) hprod_le
  obtain ⟨t, ls', hst2, htpc, hreg2, hmem2, hls', hof'⟩ :=
    muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u hupc ls
      ⟨hls.1, hls.2.1, fun i hi => by rw [hmem1]; exact hls.2.2 i hi⟩
      [r0, r1, r2, r3].prod (FracCodec.encode [r0, r1, r2, r3] [d0, d1, d2, d3])
      hprod_le henc_lt hfit hu10 hu11
  refine ⟨t, ls',
    Steps.of_eq (hst1.trans hst2) (by simp [symHorner4.res]) (by simp [symHorner4.res]),
    by rw [htpc, hu31],
    hreg1.trans hreg2 (by decide) (by decide),
    by rw [hreg2 .x12 (by decide), hu12],
    fun a ha => (hmem2 a ha).trans (hmem1 a),
    hls', hof'⟩

/-! ### Stage 0: Init bit buffer + emit 91-bit salt -/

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
    ∃ t k, k ≤ 28 ∧ Steps im s k k t ∧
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
  have hst2 := step_callAt (cur := 9) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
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
    emit_pair_run hlp.emit64 hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl 0 0 27 hbuf0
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

/-! ### Stage 1: 133 chains loop -/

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
      ∃ t steps N', steps ≤ 32 * (rem + 1) ∧ Steps im s steps steps t ∧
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
    have hst2 := step_callAt (cur := 24) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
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
      emit_pair_run hlp.emit64 hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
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
    have hst2 := step_callAt (cur := 24) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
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
      emit_pair_run hlp.emit64 hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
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
    ∃ t steps N, steps ≤ 4260 ∧ Steps im s steps steps t ∧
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

/-! ### Stage 2: `authTopRem` + 4 carried remainders -/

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
      ∃ t steps N', steps ≤ 29 * (rem + 1) ∧ Steps im s steps steps t ∧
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
    have hst2 := step_callAt (cur := 47) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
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
      emit_pair_run hlp.emit64 hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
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
    have hst2 := step_callAt (cur := 47) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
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
      emit_pair_run hlp.emit64 hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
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
    ∃ t steps N', steps ≤ 146 ∧ Steps im s steps steps t ∧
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
  -- Top remainder block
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
  have hst2 := step_callAt (cur := 36) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall1 u hupc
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
    emit_pair_run hlp.emit64 hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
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
  -- Carry loop init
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

/-! ### Stage 3: Route dispatch & shared 42-pair EVEN DAG -/

theorem route_ctz_ok (f : Fin 4) (j : Nat) (hj : j < 36) :
    let m := (routeMods f).getD j 1
    let b := (routeBits f).getD j 0
    let k := (routeDigitIndices f).getD j 0
    1 ≤ m ∧ m < 1024 ∧ b ≤ 9 ∧ 2 ^ b ∣ m ∧ (m / 2 ^ b) % 2 = 1 ∧ k < 36 := by
  revert j
  fin_cases f <;> decide +kernel

theorem dag_match_r12 : ∀ j < 14,
    (routeMods 1).getD j 1 = (routeMods 2).getD j 1 ∧
    (routeDigitIndices 1).getD j 0 = (routeDigitIndices 2).getD j 0 := by decide +kernel

theorem dag_match_s01 : ∀ j, 14 ≤ j → j < 32 →
    (routeMods 0).getD j 1 = (routeMods 1).getD j 1 ∧
    (routeDigitIndices 0).getD j 0 = (routeDigitIndices 1).getD j 0 := by decide +kernel

theorem dag_match_s23 : ∀ j, 16 ≤ j → j < 32 →
    (routeMods 2).getD j 1 = (routeMods 3).getD j 1 ∧
    (routeDigitIndices 2).getD j 0 = (routeDigitIndices 3).getD j 0 := by decide +kernel

theorem dag_match_tail4 (f : Fin 4) : ∀ j, 32 ≤ j → j < 36 →
    (routeMods 0).getD j 1 = (routeMods f).getD j 1 ∧
    (routeDigitIndices 0).getD j 0 = (routeDigitIndices f).getD j 0 := by
  fin_cases f <;> decide +kernel

/-- Partial sum of `streamOf` over slots `0 .. n-1`. -/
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

theorem pairCall_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (pos : HTPos) (nds : List Node) (hnds : ∀ x ∈ nds, InMerkle x)
    (f codeF : Fin 4) (hf : f.val = pos.flags)
    (hmods : slotMods pos = routeMods f) (hbits_eq : slotBits pos = routeBits f)
    (cur j : Nat) (hcur : cur + 2 < IDX_PACK_PAIR) (hj : j + 1 < 36)
    (hm0_eq : (routeMods codeF).getD j 1 = (routeMods f).getD j 1)
    (hk0_eq : (routeDigitIndices codeF).getD j 0 = (routeDigitIndices f).getD j 0)
    (hm1_eq : (routeMods codeF).getD (j + 1) 1 = (routeMods f).getD (j + 1) 1)
    (hk1_eq : (routeDigitIndices codeF).getD (j + 1) 0 = (routeDigitIndices f).getD (j + 1) 0)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) (pairCallCode codeF j cur))
    (N0 : Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hbuf : BitBuf s (OFF_STREAM + slotOff pos j) (N0 + streamPrefix pos nds j * 2 ^ OFF_STREAM))
    (hnode0 : NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0))
    (hnode1 : NodeAt s (BitVec.ofNat 64 (mnodeA (j + 1))) (nds.getD (j + 1) 0)) :
    ∃ t steps cyc, steps ≤ 202 ∧ cyc ≤ 232 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (cur + 3)) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 2)) ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828),
        (0x1a20 + 8 * (143 + slotIndex pos j), 0x1a20 + 8 * (143 + slotIndex pos j) + 8),
        (0x1a20 + 8 * (143 + slotIndex pos (j + 1)), 0x1a20 + 8 * (143 + slotIndex pos (j + 1)) + 8)] s t ∧
      BitBuf t (OFF_STREAM + slotOff pos (j + 2)) (N0 + streamPrefix pos nds (j + 2) * 2 ^ OFF_STREAM) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))) =
        BitVec.ofNat 64 ((nds.getD j 0).toNat / slotMod pos j / 2 ^ slotWidth pos j) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos (j + 1)))) =
        BitVec.ofNat 64 ((nds.getD (j + 1) 0).toNat / slotMod pos (j + 1) / 2 ^ slotWidth pos (j + 1)) := by
  have hwc := wire_consts
  unfold pairCallCode at hc
  rw [hm0_eq, hk0_eq, hm1_eq, hk1_eq] at hc
  set m0 := (routeMods f).getD j 1
  set b0 := (routeBits f).getD j 0
  set k0 := (routeDigitIndices f).getD j 0
  set m1 := (routeMods f).getD (j + 1) 1
  set b1 := (routeBits f).getD (j + 1) 0
  set k1 := (routeDigitIndices f).getD (j + 1) 0
  obtain ⟨hm0_1, hm0_2, hb0, hdvd0, hodd0, hk0⟩ := route_ctz_ok f j (by omega)
  obtain ⟨hm1_1, hm1_2, hb1, hdvd1, hodd1, hk1⟩ := route_ctz_ok f (j + 1) hj
  have hpair_lt : encPair m0 k0 m1 k1 < 2 ^ 32 := by unfold encPair encSlot; omega
  obtain ⟨hcLi, hcCall⟩ := CodeAt.split hc (len := 2) rfl
  obtain ⟨w, s1, hw_mod⟩ := step_li32 (rd := 5#5) (by decide) hpair_lt hcLi s hpc
  set u1 := (s.setReg .x5 w).setPC (base + BitVec.ofNat 64 (4 * cur) + 8#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (cur + 2)) := by
    rw [hu1]; dsimp only [MachineState.setPC]; rw [show (8#64 : Word) = BitVec.ofNat 64 (4 * 2) from rfl, pc_add_off]
  have s2 := step_call30At hcur (by unfold IDX_PACK_PAIR; omega) hcCall u1 hu1pc
  set u2 := (u1.setReg .x30 (base + BitVec.ofNat 64 (4 * (cur + 3)))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_PACK_PAIR)) with hu2
  have hreg_u1 : RegsPreserved [.x5] s u1 :=
    (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hreg_u2' : RegsPreserved [.x30] u1 u2 :=
    (setReg_regsPreserved (by decide) u1 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hreg_u2 : RegsPreserved [.x5, .x30] s u2 := hreg_u1.trans hreg_u2' (by decide) (by decide)
  have hmem_u2 : ∀ a, u2.getMem a = s.getMem a := fun _ => rfl
  have hsm0 : m0 = slotMod pos j := by unfold slotMod; rw [hmods]
  have hsm1 : m1 = slotMod pos (j + 1) := by unfold slotMod; rw [hmods]
  have hsk0 : k0 = slotIndex pos j := by dsimp only [k0]; unfold slotIndex routeDigitIndices; rw [← hf]
  have hsk1 : k1 = slotIndex pos (j + 1) := by dsimp only [k1]; unfold slotIndex routeDigitIndices; rw [← hf]
  have hsw0 : 64 + (56 - b0) = slotWidth pos j := by unfold slotWidth; rw [hbits_eq]; dsimp only [b0]; omega
  have hsw1 : 64 + (56 - b1) = slotWidth pos (j + 1) := by unfold slotWidth; rw [hbits_eq]; dsimp only [b1]; omega
  have hkne : k0 ≠ k1 := by
    rw [hsk0, hsk1]; intro heq
    have hspec := (slot_order_spec pos.flags (slot_mod_spec pos).1).1
    have h1 := (hspec j (by omega)).2
    have h2 := (hspec (j + 1) (by omega)).2
    unfold slotIndex at heq; rw [heq] at h1; omega
  have hnd0 : InMerkle (nds.getD j 0) := by
    by_cases hlt : j < nds.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hnds _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]; unfold InMerkle MERKLE_RADIX; decide
  have hnd1 : InMerkle (nds.getD (j + 1) 0) := by
    by_cases hlt : j + 1 < nds.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hnds _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (by omega)]; unfold InMerkle MERKLE_RADIX; decide
  have hPW : OFF_STREAM + slotOff pos j + (64 + (56 - b0)) + (64 + (56 - b1)) ≤ 22032 := by
    rw [hsw0, hsw1, show OFF_STREAM + slotOff pos j + slotWidth pos j + slotWidth pos (j + 1) =
        OFF_STREAM + ((slotOff pos j + slotWidth pos j) + slotWidth pos (j + 1)) by omega,
      ← slotOff_succ pos j (by omega), ← slotOff_succ pos (j + 1) (by omega)]
    have hle : slotOff pos (j + 2) ≤ slotOff pos N_MERKLE := by
      unfold slotOff
      have h1 : (slotBits pos).take N_MERKLE =
          (slotBits pos).take (j + 2) ++ ((slotBits pos).drop (j + 2)).take (N_MERKLE - (j + 2)) := by
        have := List.take_add (l := slotBits pos) (i := j + 2) (j := N_MERKLE - (j + 2))
        rw [show j + 2 + (N_MERKLE - (j + 2)) = N_MERKLE by omega] at this; exact this
      rw [h1, List.map_append, List.sum_append]; omega
    rw [(stream_route pos).2] at hle
    change OFF_STREAM + slotOff pos (j + 2) ≤ 22032
    omega
  have hu2_5 : (u2.getReg .x5).toNat % 2 ^ 32 = encPair m0 k0 m1 k1 := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact hw_mod
  obtain ⟨t, st3, cyc3, hst3_le, hcyc3_le, hst3, htpc, hreg3, ht13, hdig0, hdig1, hmem3, hbuf3⟩ :=
    pack_pair_run hlp u2 rfl (OFF_STREAM + slotOff pos j) (N0 + streamPrefix pos nds j * 2 ^ OFF_STREAM)
      (hbuf.of_frame (rs := []) (hreg_u2 .x15 (by decide)) (hreg_u2 .x16 (by decide))
        (hreg_u2 .x17 (by decide)) (fun a _ => hmem_u2 a) (fun _ h => by cases h))
      j hj m0 b0 k0 m1 b1 k1 hm0_1 hm0_2 hb0 hdvd0 hodd0 hk0 hm1_1 hm1_2 hb1 hdvd1 hodd1 hk1 hkne hPW
      (nds.getD j 0) (nds.getD (j + 1) 0) hnd0 hnd1
      (hnode0.of_memEqOutside (ranges := []) (fun a _ => hmem_u2 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      (hnode1.of_memEqOutside (ranges := []) (fun a _ => hmem_u2 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      hu2_5 (by rw [hreg_u2 .x13 (by decide), hx13]) (by rw [hreg_u2 .x14 (by decide), hx14])
  rw [hsm0, hsw0, hsk0] at hdig0
  rw [hsm1, hsw1, hsk1] at hdig1
  rw [hsk0, hsk1] at hmem3
  rw [hsm0, hsm1, hsw0, hsw1] at hbuf3
  have hP_eq : OFF_STREAM + slotOff pos j + slotWidth pos j + slotWidth pos (j + 1) =
      OFF_STREAM + slotOff pos (j + 2) := by
    rw [show OFF_STREAM + slotOff pos j + slotWidth pos j + slotWidth pos (j + 1) =
        OFF_STREAM + ((slotOff pos j + slotWidth pos j) + slotWidth pos (j + 1)) by omega,
      ← slotOff_succ pos j (by omega), ← slotOff_succ pos (j + 1) (by omega)]
  have hN_eq : N0 + streamPrefix pos nds j * 2 ^ OFF_STREAM +
      (nds.getD j 0).toNat / slotMod pos j % 2 ^ slotWidth pos j * 2 ^ (OFF_STREAM + slotOff pos j) +
      (nds.getD (j + 1) 0).toNat / slotMod pos (j + 1) % 2 ^ slotWidth pos (j + 1) *
        2 ^ (OFF_STREAM + slotOff pos j + slotWidth pos j) =
      N0 + streamPrefix pos nds (j + 2) * 2 ^ OFF_STREAM := by
    rw [nat_append_pow_eq N0 (streamPrefix pos nds j)
      ((nds.getD j 0).toNat / slotMod pos j % 2 ^ slotWidth pos j) OFF_STREAM (slotOff pos j),
      ← streamPrefix_succ, show OFF_STREAM + slotOff pos j + slotWidth pos j =
        OFF_STREAM + (slotOff pos j + slotWidth pos j) by omega,
      ← slotOff_succ pos j (by omega),
      nat_append_pow_eq N0 (streamPrefix pos nds (j + 1))
      ((nds.getD (j + 1) 0).toNat / slotMod pos (j + 1) % 2 ^ slotWidth pos (j + 1)) OFF_STREAM (slotOff pos (j + 1)),
      ← streamPrefix_succ]
  rw [hP_eq, hN_eq] at hbuf3
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (cur + 3)) := by
    rw [htpc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hcCall (by unfold IDX_PACK_PAIR at hcur; omega) (cur + 3)
      (by unfold IDX_PACK_PAIR at hcur; omega)
  refine ⟨t, 2 + 1 + st3, 2 + 1 + cyc3, by omega, by omega, (s1.trans s2).trans hst3,
    htpc', hreg_u2.trans hreg3 (by decide) (by decide), ht13,
    by rw [hreg3 .x14 (by decide), hreg_u2 .x14 (by decide), hx14],
    fun a ha => (hmem3 a ha).trans (hmem_u2 a), hbuf3, hdig0, hdig1⟩

theorem pairRange_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (pos : HTPos) (nds : List Node) (hnds : ∀ x ∈ nds, InMerkle x)
    (f codeF : Fin 4) (hf : f.val = pos.flags)
    (hmods : slotMods pos = routeMods f) (hbits_eq : slotBits pos = routeBits f)
    (start baseIdx : Nat) (N0 : Nat) :
    ∀ (n : Nat) (_hstart : start + 2 * n ≤ 36) (_hbase : baseIdx + 3 * n ≤ IDX_PACK_PAIR)
      (_hmatch : ∀ j, start ≤ j → j < start + 2 * n →
        (routeMods codeF).getD j 1 = (routeMods f).getD j 1 ∧
        (routeDigitIndices codeF).getD j 0 = (routeDigitIndices f).getD j 0)
      (s : MachineState),
      CodeAt im (base + BitVec.ofNat 64 (4 * baseIdx)) (pairRangeCode codeF start baseIdx n) →
      s.pc = base + BitVec.ofNat 64 (4 * baseIdx) →
      s.getReg .x13 = BitVec.ofNat 64 (mnodeA start) →
      s.getReg .x14 = 0x1a20#64 →
      BitBuf s (OFF_STREAM + slotOff pos start) (N0 + streamPrefix pos nds start * 2 ^ OFF_STREAM) →
      (∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)) →
      ∃ t steps cyc, steps ≤ 202 * n ∧ cyc ≤ 232 * n ∧ Steps im s steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (baseIdx + 3 * n)) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x13 = BitVec.ofNat 64 (mnodeA (start + 2 * n)) ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828), (0x1e98, 0x1fb8)] s t ∧
        BitBuf t (OFF_STREAM + slotOff pos (start + 2 * n))
          (N0 + streamPrefix pos nds (start + 2 * n) * 2 ^ OFF_STREAM) ∧
        (∀ j, start ≤ j → j < start + 2 * n →
          t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))) =
            BitVec.ofNat 64 ((nds.getD j 0).toNat / slotMod pos j / 2 ^ slotWidth pos j)) ∧
        (∀ k < 36, (∀ j, start ≤ j → j < start + 2 * n → slotIndex pos j ≠ k) →
          t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
            s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k)))) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ s _ hpc hx13 hx14 hbuf _
    refine ⟨s, 0, 0, by omega, by omega, Steps.refl s, by simpa using hpc,
      RegsPreserved.refl _ _, hx13, hx14, MemEqOutside.refl _ _, hbuf,
      fun j h1 h2 => by omega, fun _ _ _ => rfl⟩
  | succ n ih =>
    intro hstart hbase hmatch s hc hpc hx13 hx14 hbuf hnodes
    have hwc := wire_consts
    unfold pairRangeCode at hc
    obtain ⟨hcPre, hcLast⟩ := CodeAt.split hc (len := 3 * n) (pairRangeCode_len codeF start baseIdx n)
    obtain ⟨u, st1, cyc1, hst1_le, hcyc1_le, hst1, hupc, hreg1, hu13, hu14, hmem1, hbuf1, hdigs1, hpres1⟩ :=
      ih (by omega) (by omega) (fun j h1 h2 => hmatch j h1 (by omega)) s hcPre hpc hx13 hx14 hbuf hnodes
    have hnode_u : ∀ j < 36, NodeAt u (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := fun j hj =>
      (hnodes j hj).of_memEqOutside hmem1
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = mnodeA j + 8 := by
            rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
          rcases hr with rfl | rfl | rfl <;> (right; rw [ha]; unfold mnodeA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (mnodeA j) + 16#64).toNat = mnodeA j + 16 := by
            rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
          rcases hr with rfl | rfl | rfl <;> (right; rw [ha]; unfold mnodeA; omega))
    have hm0 := hmatch (start + 2 * n) (by omega) (by omega)
    have hm1 := hmatch (start + 2 * n + 1) (by omega) (by omega)
    obtain ⟨t, st2, cyc2, hst2_le, hcyc2_le, hst2, htpc, hreg2, ht13, ht14, hmem2, hbuf2, hdig0, hdig1⟩ :=
      pairCall_run hlp pos nds hnds f codeF hf hmods hbits_eq (baseIdx + 3 * n) (start + 2 * n)
        (by omega) (by omega) hm0.1 hm0.2 hm1.1 hm1.2 hcLast N0 u hupc hu13 hu14 hbuf1
        (hnode_u (start + 2 * n) (by omega)) (hnode_u (start + 2 * n + 1) (by omega))
    have hsi0_lt : slotIndex pos (start + 2 * n) < 36 :=
      ((slot_order_spec pos.flags (slot_mod_spec pos).1).1 (start + 2 * n) (by omega)).1
    have hsi1_lt : slotIndex pos (start + 2 * n + 1) < 36 :=
      ((slot_order_spec pos.flags (slot_mod_spec pos).1).1 (start + 2 * n + 1) (by omega)).1
    have hmem2' : MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828), (0x1e98, 0x1fb8)] u t :=
      hmem2.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ha _ (by simp)
        · exact ha _ (by simp)
        · have h0 := ha (0x1e98, 0x1fb8) (by simp); omega
        · have h0 := ha (0x1e98, 0x1fb8) (by simp); omega)
    have hmem2_other : ∀ k < 36, slotIndex pos (start + 2 * n) ≠ k → slotIndex pos (start + 2 * n + 1) ≠ k →
        t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
          u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) := by
      intro k hk hne0 hne1
      have ha : (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))).toNat = 0x1a20 + 8 * (143 + k) :=
        bv_ofNat_toNat_of_lt (by omega)
      exact hmem2 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · right; rw [ha]; omega
        · right; rw [ha]; omega
        · rw [ha]; omega
        · rw [ha]; omega)
    refine ⟨t, st1 + st2, cyc1 + cyc2, by omega, by omega, hst1.trans hst2,
      by rw [htpc, show baseIdx + 3 * n + 3 = baseIdx + 3 * (n + 1) by omega],
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
      by rw [ht13, show start + 2 * n + 2 = start + 2 * (n + 1) by omega],
      ht14, hmem1.trans hmem2',
      by simpa [show start + 2 * n + 2 = start + 2 * (n + 1) by omega] using hbuf2,
      ?_, ?_⟩
    · intro j hj1 hj2
      by_cases hje0 : j = start + 2 * n
      · subst hje0; exact hdig0
      · by_cases hje1 : j = start + 2 * n + 1
        · subst hje1; exact hdig1
        · have hjlt : j < start + 2 * n := by omega
          have hspec := (slot_order_spec pos.flags (slot_mod_spec pos).1).1
          have hsi_j : slotIndex pos j < 36 := (hspec j (by omega)).1
          have hne0 : slotIndex pos (start + 2 * n) ≠ slotIndex pos j := by
            intro heq; have h1 := (hspec j (by omega)).2; have h2 := (hspec (start + 2 * n) (by omega)).2
            unfold slotIndex at heq; rw [← heq] at h1; omega
          have hne1 : slotIndex pos (start + 2 * n + 1) ≠ slotIndex pos j := by
            intro heq; have h1 := (hspec j (by omega)).2; have h2 := (hspec (start + 2 * n + 1) (by omega)).2
            unfold slotIndex at heq; rw [← heq] at h1; omega
          rw [hmem2_other _ hsi_j hne0 hne1]
          exact hdigs1 j hj1 hjlt
    · intro k hk hne
      rw [hmem2_other k hk (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega))]
      exact hpres1 k hk (fun j h1 h2 => hne j h1 (by omega))

shrincs_block symSeg3DispPre := symRun {} seg3_disp_pre 0x1000#64 16
private theorem indepSeg3DispPre : allPcIndep seg3_disp_pre = true := rfl
private theorem presSeg3DispPre : regFilePreserved [.x5, .x6, .x7] symSeg3DispPre.res.st.regs = true := rfl

shrincs_block symSeg3H0 := symRun {} seg3_h0 0x1000#64 4
private theorem indepSeg3H0 : allPcIndep seg3_h0 = true := rfl
private theorem presSeg3H0 : regFilePreserved [] symSeg3H0.res.st.regs = true := rfl

shrincs_block symSeg3H3 := symRun {} seg3_h3 0x1000#64 6
private theorem indepSeg3H3 : allPcIndep seg3_h3 = true := rfl
private theorem presSeg3H3 : regFilePreserved [.x5] symSeg3H3.res.st.regs = true := rfl

shrincs_block symSeg3Hs := symRun {} seg3_hs 0x1000#64 4
private theorem indepSeg3Hs : allPcIndep seg3_hs = true := rfl
private theorem presSeg3Hs : regFilePreserved [] symSeg3Hs.res.st.regs = true := rfl

shrincs_block symSeg3R12Mid := symRun {} seg3_r12_mid 0x1000#64 8
private theorem indepSeg3R12Mid : allPcIndep seg3_r12_mid = true := rfl
private theorem presSeg3R12Mid : regFilePreserved [.x5, .x6] symSeg3R12Mid.res.st.regs = true := rfl

private theorem decode_seg3_j_tail4 :
    decodeInstruction 0x1280006f#32 = some (.base (.JAL .x0 (BitVec.ofNat 21 296))) := rfl
private theorem decode_seg3_j_s23 :
    decodeInstruction 0xf3dff06f#32 = some (.base (.JAL .x0 (0x1fff3c#21))) := rfl

private theorem nodes_frame_dag {s t : MachineState} {nds : List Node}
    (hnodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0))
    (hmem : MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828), (0x1e98, 0x1fb8)] s t) :
    ∀ j < 36, NodeAt t (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := by
  have hwc := wire_consts
  intro j hj
  exact (hnodes j hj).of_memEqOutside hmem
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega))
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have ha : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = mnodeA j + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      rcases hr with rfl | rfl | rfl <;> (right; rw [ha]; unfold mnodeA; omega))
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have ha : (BitVec.ofNat 64 (mnodeA j) + 16#64).toNat = mnodeA j + 16 := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      rcases hr with rfl | rfl | rfl <;> (right; rw [ha]; unfold mnodeA; omega))

private theorem slotIndex_ne_of_ne (pos : HTPos) {i j : Nat} (hi : i < 36) (hj : j < 36) (hne : i ≠ j) :
    slotIndex pos i ≠ slotIndex pos j := by
  intro heq
  have hspec := (slot_order_spec pos.flags (slot_mod_spec pos).1).1
  have h1 := (hspec i hi).2; have h2 := (hspec j hj).2
  unfold slotIndex at heq; rw [heq] at h1; omega

theorem stage3_run {im : Image} {base : Word}
    (hc3 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3)) seg3) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3))
    (p : ParsedSig) (nds : List Node) (gd : GoodDigest)
    (hnds : ∀ x ∈ nds, InMerkle x) (hpf : PackFields p gd nds)
    (hdig : DigestInMem s gd)
    (hnodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0))
    (hx13 : s.getReg .x13 = 0x30a0#64) (hx14 : s.getReg .x14 = 0x1a20#64)
    (N : Nat) (hbuf : BitBuf s OFF_STREAM N)
    (hbits : ∀ k < OFF_STREAM, N.testBit k = (encodeSig p).getLsbD k) :
    ∃ t steps cyc N', steps ≤ 3700 ∧ cyc ≤ 4250 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1830), (0x1e98, 0x1fb8)] s t ∧
      BitBuf t OFF_SMALL N' ∧
      (∀ k < OFF_SMALL, N'.testBit k = (encodeSig p).getLsbD k) ∧
      (∀ k < 36, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (if h : k < N_MERKLE then p.hi ⟨k, h⟩ else 0)) := by
  have hwc := wire_consts
  -- Split seg3 into all 12 modular slices
  unfold seg3 at hc3
  obtain ⟨p11, hcTail4⟩  := CodeAt.split hc3 (len := 138) (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, seg3_s23, seg3_j_tail4, seg3_r3_pre, seg3_j_s23, seg3_r0_pre, seg3_s01, pairRangeCode_len])
  obtain ⟨p10, hcS01⟩    := CodeAt.split p11 (len := 111) (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, seg3_s23, seg3_j_tail4, seg3_r3_pre, seg3_j_s23, seg3_r0_pre, pairRangeCode_len])
  obtain ⟨p9,  hcR0Pre⟩  := CodeAt.split p10 (len := 90)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, seg3_s23, seg3_j_tail4, seg3_r3_pre, seg3_j_s23, pairRangeCode_len])
  obtain ⟨p8,  hcJS23⟩   := CodeAt.split p9  (len := 89)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, seg3_s23, seg3_j_tail4, seg3_r3_pre, pairRangeCode_len])
  obtain ⟨p7,  hcR3Pre⟩  := CodeAt.split p8  (len := 65)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, seg3_s23, seg3_j_tail4, pairRangeCode_len])
  obtain ⟨p6,  hcJTail4⟩ := CodeAt.split p7  (len := 64)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, seg3_s23, pairRangeCode_len])
  obtain ⟨p5,  hcS23⟩    := CodeAt.split p6  (len := 40)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, seg3_r2_pair, pairRangeCode_len])
  obtain ⟨p4,  hcR2Pair⟩ := CodeAt.split p5  (len := 37)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, seg3_r12_mid, pairRangeCode_len])
  obtain ⟨p3,  hcR12Mid⟩ := CodeAt.split p4  (len := 34)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs, seg3_r12_pre, pairRangeCode_len])
  obtain ⟨p2,  hcR12Pre⟩ := CodeAt.split p3  (len := 13)  (by simp [seg3_disp_pre, seg3_disp_head, seg3_h0, seg3_h3, seg3_hs])
  obtain ⟨hcPre, hcHead⟩ := CodeAt.split p2  (len := 9)   rfl
  unfold seg3_disp_head at hcHead
  obtain ⟨hH1, hcHs⟩ := CodeAt.split hcHead (len := 3) rfl
  obtain ⟨hcH0, hcH3⟩ := CodeAt.split hH1 (len := 1) rfl
  -- Step 1: Compute flags in x6 (`seg3_disp_pre`)
  have hobl0 : symSeg3DispPre.res.obligs s := by
    simp [Result.obligs, symSeg3DispPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst0 := symRun_reloc symSeg3DispPre indepSeg3DispPre hcPre s hpc hobl0
  set u0 := symSeg3DispPre.res.st.toState s
    (symSeg3DispPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG3)) - 0x1000#64)) with hu0
  have hreg0 : RegsPreserved [.x5, .x6, .x7] s u0 := SymState.regsPreserved presSeg3DispPre s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 60) := by
    simp only [hu0, SymState.toState_pc, symSeg3DispPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG3)) _ _ (by decide)
  have hlf1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 gd.pos.lf1.val := by
    simpa [ADDR_POS, HTPos.leafAt] using hdig.leaf 1 (by decide)
  have hlf3 : s.getMem 0x1100#64 = BitVec.ofNat 64 gd.pos.lf3.val := by
    simpa [ADDR_POS, HTPos.leafAt] using hdig.leaf 3 (by decide)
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
  have hu0_6 : u0.getReg .x6 = BitVec.ofNat 64 gd.pos.flags := by
    simp only [hu0, SymState.toState_getReg, symSeg3DispPre.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, show (0x1000#64 + 0xf0#64 : Word) = 0x10f0#64 from rfl,
      show (0x1000#64 + 0x100#64 : Word) = 0x1100#64 from rfl, hlf1, hlf3, hsh1, hsh3,
      show (1#64 : Word).toNat % 64 = 1 from rfl]
    unfold HTPos.flags
    have h1 : shallow 1 gd.pos.lf1.val < 2 := by unfold shallow; split <;> decide
    have h3 : shallow 3 gd.pos.lf3.val < 2 := by unfold shallow; split <;> decide
    rw [bv_or_shift_eq_add h1 (by decide) (by omega : shallow 3 gd.pos.lf3.val * 2 ^ 1 < 2 ^ 64)]
    congr 1; omega
  -- Shared setup for all 4 routes
  set f : Fin 4 := ⟨gd.pos.flags, (slot_mod_spec gd.pos).1⟩
  have hrl := route_layout gd.pos
  have hbuf0 : BitBuf u0 (OFF_STREAM + slotOff gd.pos 0) (N + streamPrefix gd.pos nds 0 * 2 ^ OFF_STREAM) := by
    simpa [slotOff, streamPrefix] using hbuf.of_frame (rs := []) (hreg0 .x15 (by decide))
      (hreg0 .x16 (by decide)) (hreg0 .x17 (by decide)) (fun a _ => hmem0 a) (fun _ h => by cases h)
  have hnodes0 : ∀ j < 36, NodeAt u0 (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := fun j hj =>
    (hnodes j hj).of_memEqOutside (ranges := []) (fun a _ => hmem0 a)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hu0_13 : u0.getReg .x13 = BitVec.ofNat 64 (mnodeA 0) := by
    rw [hreg0 .x13 (by decide), hx13]; rfl
  have hu0_14 : u0.getReg .x14 = 0x1a20#64 := by rw [hreg0 .x14 (by decide), hx14]
  have finalize : ∀ (v : MachineState) (st cyc : Nat),
      st ≤ 3700 → cyc ≤ 4250 → Steps im s st cyc v →
      v.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4) →
      RegsPreserved leafClob s v → v.getReg .x14 = 0x1a20#64 →
      MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1830), (0x1e98, 0x1fb8)] s v →
      BitBuf v (OFF_STREAM + slotOff gd.pos 36) (N + streamPrefix gd.pos nds 36 * 2 ^ OFF_STREAM) →
      (∀ j < 36, v.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex gd.pos j))) =
        BitVec.ofNat 64 ((nds.getD j 0).toNat / slotMod gd.pos j / 2 ^ slotWidth gd.pos j)) →
      ∃ t steps cyc N', steps ≤ 3700 ∧ cyc ≤ 4250 ∧ Steps im s steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4) ∧ RegsPreserved leafClob s t ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1830), (0x1e98, 0x1fb8)] s t ∧
        BitBuf t OFF_SMALL N' ∧
        (∀ k < OFF_SMALL, N'.testBit k = (encodeSig p).getLsbD k) ∧
        (∀ k < 36, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
          BitVec.ofNat 64 (if h : k < N_MERKLE then p.hi ⟨k, h⟩ else 0)) := by
    intro v st cyc hst_le hcyc_le hst hvpc hreg hv14 hmem hbufv hdigsv
    rw [(stream_route gd.pos).2, streamPrefix_36, ← hpf.2] at hbufv
    refine ⟨v, st, cyc, N + p.stream.toNat * 2 ^ OFF_STREAM, hst_le, hcyc_le, hst,
      hvpc, hreg, hv14, hmem, hbufv, ?_, ?_⟩
    · intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < OFF_STREAM
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1]; unfold encodeSig; rw [ofBits_getLsbD _ _ _ (by omega)]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hk1, if_pos hk, BitVec.getLsbD]
    · intro k hk
      rw [dif_pos hk, hpf.1 ⟨k, hk⟩]; unfold highOf
      have hsb := (slot_order_spec gd.pos.flags (slot_mod_spec gd.pos).1).2 k hk
      have hd := hdigsv (slotBack gd.pos k) hsb.1
      have hidx : slotIndex gd.pos (slotBack gd.pos k) = k := hsb.2
      rwa [hidx] at hd
  have hmem_widen : ∀ {a b : MachineState},
      MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1828), (0x1e98, 0x1fb8)] a b →
      MemEqOutside [(80, 80 + S_BYTES), (0x1820, 0x1830), (0x1e98, 0x1fb8)] a b :=
    fun hm => hm.mono (fun x hx r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hx _ (by simp)
      · have := hx (0x1820, 0x1830) (by simp); omega
      · exact hx _ (by simp))
  -- Step 2: Run `seg3_h0` (`beq x6, x0, r0_pre`)
  have hstH0 := symRun_reloc symSeg3H0 indepSeg3H0 hcH0 u0 hu0pc
    (by simp [Result.obligs, symSeg3H0.res, Oblig.all])
  set u1 := symSeg3H0.res.st.toState u0
    (symSeg3H0.res.pc.eval u0 + ((base + BitVec.ofNat 64 (4 * 60)) - 0x1000#64)) with hu1
  have hregH0 : RegsPreserved [] u0 u1 := SymState.regsPreserved presSeg3H0 u0 _
  have hmemH0 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have hflg_lt : gd.pos.flags < 4 := (slot_mod_spec gd.pos).1
  rcases (show gd.pos.flags = 0 ∨ gd.pos.flags = 1 ∨ gd.pos.flags = 2 ∨ gd.pos.flags = 3 by omega)
    with hf0 | hf1 | hf2 | hf3
  · -- ROUTE 0: r0_pre [0..14) -> s01 [14..32) -> tail4 [32..36)
    have hf_eq : f = 0 := Fin.ext hf0
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 141) := by
      simp only [hu1, SymState.toState_pc, symSeg3H0.res, E.eval, CmpOp.eval, hu0_6, hf0]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 60)) _ _ (by decide)
    obtain ⟨v1, st1, cyc1, hst1_le, hcyc1_le, hst1, hv1pc, hreg1, hv1_13, hv1_14, hmem1, hbuf1, hdig1, _⟩ :=
      pairRange_run hlp gd.pos nds hnds f 0 rfl hrl.1 hrl.2 0 141 N 7 (by decide) (by decide)
        (fun j _ _ => by rw [hf_eq]; exact ⟨rfl, rfl⟩) u1 hcR0Pre hu1pc
        (by rw [hregH0 .x13 (by decide), hu0_13]) (by rw [hregH0 .x14 (by decide), hu0_14])
        (hbuf0.of_frame (rs := []) (hregH0 .x15 (by decide)) (hregH0 .x16 (by decide)) (hregH0 .x17 (by decide))
          (fun a _ => hmemH0 a) (fun _ h => by cases h))
        (fun j hj => (hnodes0 j hj).of_memEqOutside (ranges := []) (fun a _ => hmemH0 a)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    obtain ⟨v2, st2, cyc2, hst2_le, hcyc2_le, hst2, hv2pc, hreg2, hv2_13, hv2_14, hmem2, hbuf2, hdig2, hpres2⟩ :=
      pairRange_run hlp gd.pos nds hnds f 0 rfl hrl.1 hrl.2 14 162 N 9 (by decide) (by decide)
        (fun j _ _ => by rw [hf_eq]; exact ⟨rfl, rfl⟩) v1 hcS01 hv1pc hv1_13 hv1_14 hbuf1
        (nodes_frame_dag (fun j hj => (hnodes0 j hj).of_memEqOutside (ranges := []) (fun a _ => hmemH0 a)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) hmem1)
    obtain ⟨v3, st3, cyc3, hst3_le, hcyc3_le, hst3, hv3pc, hreg3, _, hv3_14, hmem3, hbuf3, hdig3, hpres3⟩ :=
      pairRange_run hlp gd.pos nds hnds f 0 rfl hrl.1 hrl.2 32 189 N 2 (by decide) (by decide)
        (fun j h1 h2 => dag_match_tail4 f j h1 h2) v2 hcTail4 hv2pc hv2_13 hv2_14 hbuf2
        (nodes_frame_dag (nodes_frame_dag (fun j hj => (hnodes0 j hj).of_memEqOutside (ranges := [])
          (fun a _ => hmemH0 a) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) hmem1) hmem2)
    have hreg_u1 : RegsPreserved [.x5, .x6, .x7] s u1 := hreg0.trans hregH0 (fun _ h => h) (by decide)
    have hreg_s1 : RegsPreserved leafClob s v1 := hreg_u1.trans hreg1 (by decide) (fun _ h => h)
    apply finalize v3 (9 + 1 + st1 + st2 + st3) (9 + 1 + cyc1 + cyc2 + cyc3) (by omega) (by omega)
      (((((Steps.of_eq hst0 (by simp [symSeg3DispPre.res]) (by simp [symSeg3DispPre.res])).trans
        (Steps.of_eq hstH0 (by simp [symSeg3H0.res]) (by simp [symSeg3H0.res]))).trans hst1).trans hst2).trans hst3)
      hv3pc ((hreg_s1.trans hreg2 (fun _ h => h) (fun _ h => h)).trans hreg3 (fun _ h => h) (fun _ h => h)) hv3_14
      (fun a ha => by
        rw [hmem_widen hmem3 a ha, hmem_widen hmem2 a ha, hmem_widen hmem1 a ha, hmemH0 a, hmem0 a])
      hbuf3
    intro j hj
    have hsi : slotIndex gd.pos j < 36 := ((slot_order_spec gd.pos.flags (slot_mod_spec gd.pos).1).1 j hj).1
    by_cases h14 : j < 14
    · rw [hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
        hpres2 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega))]
      exact hdig1 j (Nat.zero_le _) h14
    · by_cases h32 : j < 32
      · rw [hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega))]
        exact hdig2 j (by omega) h32
      · exact hdig3 j (by omega) hj
  · -- ROUTE 1: h3(nt) -> hs(sd x6) -> r12_pre [0..14) -> r12_mid(taken -> s01) -> s01 [14..32) -> tail4 [32..36)
    have hf_eq : f = 1 := Fin.ext hf1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 61) := by
      simp only [hu1, SymState.toState_pc, symSeg3H0.res, E.eval, CmpOp.eval, hu0_6, hf1,
        show (BitVec.ofNat 64 1 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 60)) _ _ (by decide)
    have hstH3 := symRun_reloc symSeg3H3 indepSeg3H3 hcH3 u1 hu1pc
      (by simp [Result.obligs, symSeg3H3.res, Oblig.all])
    set u2 := symSeg3H3.res.st.toState u1
      (symSeg3H3.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with hu2
    have hregH3 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved presSeg3H3 u1 _
    have hmemH3 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [hu2, SymState.toState_pc, symSeg3H3.res, E.eval, CmpOp.eval,
        hregH0 .x6 (by decide), hu0_6, hf1, show (BitVec.ofNat 64 1 == 3#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 61)) _ _ (by decide)
    have hu2_14 : u2.getReg .x14 = 0x1a20#64 := by
      rw [hregH3 .x14 (by decide), hregH0 .x14 (by decide), hu0_14]
    have hspill_eq : (0x1a20#64 : Word) + 0xfffffffffffffe08#64 = 0x1828#64 := rfl
    have hoblHs : symSeg3Hs.res.obligs u2 := by
      simp only [Result.obligs, symSeg3Hs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu2_14, hspill_eq]
      decide
    have hstHs := symRun_reloc symSeg3Hs indepSeg3Hs hcHs u2 hu2pc hoblHs
    set u3 := symSeg3Hs.res.st.toState u2
      (symSeg3Hs.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 63)) - 0x1000#64)) with hu3
    have hregHs : RegsPreserved [] u2 u3 := SymState.regsPreserved presSeg3Hs u2 _
    have hmemHs : MemEqOutside [(0x1828, 0x1830)] u2 u3 := by
      apply SymState.memEqOutside u2 _
      intro kv hkv a ha
      have h0 := ha (0x1828, 0x1830) (by simp)
      simp only [symSeg3Hs.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hu2_14, hspill_eq] at this; change a.toNat = 0x1828 at this; omega
    have hu3_spill : u3.getMem 0x1828#64 = BitVec.ofNat 64 1 := by
      rw [hu3, SymState.toState_getMem]
      dsimp only [symSeg3Hs.res, memEval, Addr.eval, E.eval]
      exact (if_pos (by rw [hu2_14, hspill_eq])).trans (by rw [hregH3 .x6 (by decide), hregH0 .x6 (by decide), hu0_6, hf1])
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 64) := by
      simp only [hu3, SymState.toState_pc, symSeg3Hs.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 63)) _ _ (by decide)
    have hmem_u3 : MemEqOutside [(0x1828, 0x1830)] u0 u3 := fun a ha => by
      rw [hmemHs a ha, hmemH3 a, hmemH0 a]
    have hreg_u3 : RegsPreserved [.x5] u0 u3 :=
      (hregH0.trans hregH3 (by decide) (fun _ h => h)).trans hregHs (fun _ h => h) (by decide)
    have hnodes_u3 : ∀ j < 36, NodeAt u3 (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := fun j hj =>
      (hnodes0 j hj).of_memEqOutside hmem_u3
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
    obtain ⟨v1, st1, cyc1, hst1_le, hcyc1_le, hst1, hv1pc, hreg1, hv1_13, hv1_14, hmem1, hbuf1, hdig1, _⟩ :=
      pairRange_run hlp gd.pos nds hnds f 1 rfl hrl.1 hrl.2 0 64 N 7 (by decide) (by decide)
        (fun j _ _ => by rw [hf_eq]; exact ⟨rfl, rfl⟩) u3 hcR12Pre hu3pc
        (by rw [hreg_u3 .x13 (by decide), hu0_13]) (by rw [hreg_u3 .x14 (by decide), hu0_14])
        (hbuf0.of_frame (hreg_u3 .x15 (by decide)) (hreg_u3 .x16 (by decide)) (hreg_u3 .x17 (by decide))
          hmem_u3 (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; omega))
        hnodes_u3
    have hv1_spill : v1.getMem 0x1828#64 = BitVec.ofNat 64 1 := by
      rw [hmem1 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · right; change 80 + S_BYTES ≤ 0x1828; omega
        · right; change 0x1828 ≤ 0x1828; omega
        · left; change 0x1828 < 0x1e98; decide), hu3_spill]
    have hoblMid : symSeg3R12Mid.res.obligs v1 := by
      simp only [Result.obligs, symSeg3R12Mid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hv1_14, hspill_eq]
      decide
    have hstMid := symRun_reloc symSeg3R12Mid indepSeg3R12Mid hcR12Mid v1 hv1pc hoblMid
    set v1' := symSeg3R12Mid.res.st.toState v1
      (symSeg3R12Mid.res.pc.eval v1 + ((base + BitVec.ofNat 64 (4 * 85)) - 0x1000#64)) with hv1'
    have hregMid : RegsPreserved [.x5, .x6] v1 v1' := SymState.regsPreserved presSeg3R12Mid v1 _
    have hmemMid : ∀ a, v1'.getMem a = v1.getMem a := SymState.memEq_of_nil rfl v1 _
    have hv1'pc : v1'.pc = base + BitVec.ofNat 64 (4 * 162) := by
      simp only [hv1', SymState.toState_pc, symSeg3R12Mid.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval,
        LoadKind.fromWord, hv1_14, hspill_eq, hv1_spill, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 85)) _ _ (by decide)
    have hnodes_v1' : ∀ j < 36, NodeAt v1' (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := fun j hj =>
      (nodes_frame_dag hnodes_u3 hmem1 j hj).of_memEqOutside (ranges := []) (fun a _ => hmemMid a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨v2, st2, cyc2, hst2_le, hcyc2_le, hst2, hv2pc, hreg2, hv2_13, hv2_14, hmem2, hbuf2, hdig2, hpres2⟩ :=
      pairRange_run hlp gd.pos nds hnds f 0 rfl hrl.1 hrl.2 14 162 N 9 (by decide) (by decide)
        (fun j h1 h2 => by rw [hf_eq]; exact dag_match_s01 j h1 h2) v1' hcS01 hv1'pc
        (by rw [hregMid .x13 (by decide), hv1_13]) (by rw [hregMid .x14 (by decide), hv1_14])
        (hbuf1.of_frame (rs := []) (hregMid .x15 (by decide)) (hregMid .x16 (by decide))
          (hregMid .x17 (by decide)) (fun a _ => hmemMid a) (fun _ h => by cases h))
        hnodes_v1'
    obtain ⟨v3, st3, cyc3, hst3_le, hcyc3_le, hst3, hv3pc, hreg3, _, hv3_14, hmem3, hbuf3, hdig3, hpres3⟩ :=
      pairRange_run hlp gd.pos nds hnds f 0 rfl hrl.1 hrl.2 32 189 N 2 (by decide) (by decide)
        (fun j h1 h2 => dag_match_tail4 f j h1 h2) v2 hcTail4 hv2pc hv2_13 hv2_14 hbuf2
        (nodes_frame_dag hnodes_v1' hmem2)
    have hreg_su3 : RegsPreserved [.x5, .x6, .x7] s u3 := hreg0.trans hreg_u3 (by decide) (by decide)
    have hreg_sv1 : RegsPreserved leafClob s v1 := hreg_su3.trans hreg1 (by decide) (fun _ h => h)
    apply finalize v3 (9 + 1 + 2 + 1 + st1 + 3 + st2 + st3) (9 + 1 + 2 + 1 + cyc1 + 3 + cyc2 + cyc3)
      (by omega) (by omega)
      ((((((((Steps.of_eq hst0 (by simp [symSeg3DispPre.res]) (by simp [symSeg3DispPre.res])).trans
        (Steps.of_eq hstH0 (by simp [symSeg3H0.res]) (by simp [symSeg3H0.res]))).trans
        (Steps.of_eq hstH3 (by simp [symSeg3H3.res]) (by simp [symSeg3H3.res]))).trans
        (Steps.of_eq hstHs (by simp [symSeg3Hs.res]) (by simp [symSeg3Hs.res]))).trans hst1).trans
        (Steps.of_eq hstMid (by simp [symSeg3R12Mid.res]) (by simp [symSeg3R12Mid.res]))).trans hst2).trans hst3)
      hv3pc
      (((hreg_sv1.trans hregMid (fun _ h => h) (by decide)).trans hreg2 (fun _ h => h) (fun _ h => h)).trans
        hreg3 (fun _ h => h) (fun _ h => h))
      hv3_14
      (fun a ha => by
        rw [hmem_widen hmem3 a ha, hmem_widen hmem2 a ha, hmemMid a, hmem_widen hmem1 a ha,
          hmem_u3 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; have := ha (0x1820, 0x1830) (by simp); omega),
          hmem0 a])
      hbuf3
    intro j hj
    have hsi : slotIndex gd.pos j < 36 := ((slot_order_spec gd.pos.flags (slot_mod_spec gd.pos).1).1 j hj).1
    by_cases h14 : j < 14
    · rw [hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
        hpres2 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)), hmemMid]
      exact hdig1 j (Nat.zero_le _) h14
    · by_cases h32 : j < 32
      · rw [hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega))]
        exact hdig2 j (by omega) h32
      · exact hdig3 j (by omega) hj
  · -- ROUTE 2: h3(nt) -> hs(sd x6) -> r12_pre [0..14) -> r12_mid(nt) -> r2_pair [14..16) -> s23 [16..32) -> j tail4 -> tail4 [32..36)
    have hf_eq : f = 2 := Fin.ext hf2
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 61) := by
      simp only [hu1, SymState.toState_pc, symSeg3H0.res, E.eval, CmpOp.eval, hu0_6, hf2,
        show (BitVec.ofNat 64 2 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 60)) _ _ (by decide)
    have hstH3 := symRun_reloc symSeg3H3 indepSeg3H3 hcH3 u1 hu1pc
      (by simp [Result.obligs, symSeg3H3.res, Oblig.all])
    set u2 := symSeg3H3.res.st.toState u1
      (symSeg3H3.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with hu2
    have hregH3 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved presSeg3H3 u1 _
    have hmemH3 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [hu2, SymState.toState_pc, symSeg3H3.res, E.eval, CmpOp.eval,
        hregH0 .x6 (by decide), hu0_6, hf2, show (BitVec.ofNat 64 2 == 3#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 61)) _ _ (by decide)
    have hu2_14 : u2.getReg .x14 = 0x1a20#64 := by
      rw [hregH3 .x14 (by decide), hregH0 .x14 (by decide), hu0_14]
    have hspill_eq : (0x1a20#64 : Word) + 0xfffffffffffffe08#64 = 0x1828#64 := rfl
    have hoblHs : symSeg3Hs.res.obligs u2 := by
      simp only [Result.obligs, symSeg3Hs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu2_14, hspill_eq]
      decide
    have hstHs := symRun_reloc symSeg3Hs indepSeg3Hs hcHs u2 hu2pc hoblHs
    set u3 := symSeg3Hs.res.st.toState u2
      (symSeg3Hs.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 63)) - 0x1000#64)) with hu3
    have hregHs : RegsPreserved [] u2 u3 := SymState.regsPreserved presSeg3Hs u2 _
    have hmemHs : MemEqOutside [(0x1828, 0x1830)] u2 u3 := by
      apply SymState.memEqOutside u2 _
      intro kv hkv a ha
      have h0 := ha (0x1828, 0x1830) (by simp)
      simp only [symSeg3Hs.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hu2_14, hspill_eq] at this; change a.toNat = 0x1828 at this; omega
    have hu3_spill : u3.getMem 0x1828#64 = BitVec.ofNat 64 2 := by
      rw [hu3, SymState.toState_getMem]
      dsimp only [symSeg3Hs.res, memEval, Addr.eval, E.eval]
      exact (if_pos (by rw [hu2_14, hspill_eq])).trans (by rw [hregH3 .x6 (by decide), hregH0 .x6 (by decide), hu0_6, hf2])
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 64) := by
      simp only [hu3, SymState.toState_pc, symSeg3Hs.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 63)) _ _ (by decide)
    have hmem_u3 : MemEqOutside [(0x1828, 0x1830)] u0 u3 := fun a ha => by
      rw [hmemHs a ha, hmemH3 a, hmemH0 a]
    have hreg_u3 : RegsPreserved [.x5] u0 u3 :=
      (hregH0.trans hregH3 (by decide) (fun _ h => h)).trans hregHs (fun _ h => h) (by decide)
    have hnodes_u3 : ∀ j < 36, NodeAt u3 (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := fun j hj =>
      (hnodes0 j hj).of_memEqOutside hmem_u3
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
    obtain ⟨v1, st1, cyc1, hst1_le, hcyc1_le, hst1, hv1pc, hreg1, hv1_13, hv1_14, hmem1, hbuf1, hdig1, _⟩ :=
      pairRange_run hlp gd.pos nds hnds f 1 rfl hrl.1 hrl.2 0 64 N 7 (by decide) (by decide)
        (fun j _ h2 => by rw [hf_eq]; exact dag_match_r12 j h2) u3 hcR12Pre hu3pc
        (by rw [hreg_u3 .x13 (by decide), hu0_13]) (by rw [hreg_u3 .x14 (by decide), hu0_14])
        (hbuf0.of_frame (hreg_u3 .x15 (by decide)) (hreg_u3 .x16 (by decide)) (hreg_u3 .x17 (by decide))
          hmem_u3 (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; omega))
        hnodes_u3
    have hv1_spill : v1.getMem 0x1828#64 = BitVec.ofNat 64 2 := by
      rw [hmem1 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · right; change 80 + S_BYTES ≤ 0x1828; omega
        · right; change 0x1828 ≤ 0x1828; omega
        · left; change 0x1828 < 0x1e98; decide), hu3_spill]
    have hoblMid : symSeg3R12Mid.res.obligs v1 := by
      simp only [Result.obligs, symSeg3R12Mid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hv1_14, hspill_eq]
      decide
    have hstMid := symRun_reloc symSeg3R12Mid indepSeg3R12Mid hcR12Mid v1 hv1pc hoblMid
    set v1' := symSeg3R12Mid.res.st.toState v1
      (symSeg3R12Mid.res.pc.eval v1 + ((base + BitVec.ofNat 64 (4 * 85)) - 0x1000#64)) with hv1'
    have hregMid : RegsPreserved [.x5, .x6] v1 v1' := SymState.regsPreserved presSeg3R12Mid v1 _
    have hmemMid : ∀ a, v1'.getMem a = v1.getMem a := SymState.memEq_of_nil rfl v1 _
    have hv1'pc : v1'.pc = base + BitVec.ofNat 64 (4 * 88) := by
      simp only [hv1', SymState.toState_pc, symSeg3R12Mid.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval,
        LoadKind.fromWord, hv1_14, hspill_eq, hv1_spill,
        show (BitVec.ofNat 64 2 == 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 85)) _ _ (by decide)
    have hnodes_v1' : ∀ j < 36, NodeAt v1' (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := fun j hj =>
      (nodes_frame_dag hnodes_u3 hmem1 j hj).of_memEqOutside (ranges := []) (fun a _ => hmemMid a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨v2, st2, cyc2, hst2_le, hcyc2_le, hst2, hv2pc, hreg2, hv2_13, hv2_14, hmem2, hbuf2, hdig2, hpres2⟩ :=
      pairRange_run hlp gd.pos nds hnds f 2 rfl hrl.1 hrl.2 14 88 N 1 (by decide) (by decide)
        (fun j _ _ => by rw [hf_eq]; exact ⟨rfl, rfl⟩) v1' hcR2Pair hv1'pc
        (by rw [hregMid .x13 (by decide), hv1_13]) (by rw [hregMid .x14 (by decide), hv1_14])
        (hbuf1.of_frame (rs := []) (hregMid .x15 (by decide)) (hregMid .x16 (by decide))
          (hregMid .x17 (by decide)) (fun a _ => hmemMid a) (fun _ h => by cases h))
        hnodes_v1'
    obtain ⟨v3, st3, cyc3, hst3_le, hcyc3_le, hst3, hv3pc, hreg3, hv3_13, hv3_14, hmem3, hbuf3, hdig3, hpres3⟩ :=
      pairRange_run hlp gd.pos nds hnds f 2 rfl hrl.1 hrl.2 16 91 N 8 (by decide) (by decide)
        (fun j _ _ => by rw [hf_eq]; exact ⟨rfl, rfl⟩) v2 hcS23 hv2pc hv2_13 hv2_14 hbuf2
        (nodes_frame_dag hnodes_v1' hmem2)
    have hstJ := Steps.of_j (by rw [hcJTail4.fetch v3 hv3pc, decode_seg3_j_tail4])
    set v3' := v3.setPC (v3.pc + signExtend21 (BitVec.ofNat 21 296)) with hv3'
    have hv3'pc : v3'.pc = base + BitVec.ofNat 64 (4 * 189) := by
      rw [hv3']; dsimp only [MachineState.setPC]; rw [hv3pc, signExtend21_ofNat_lt (by decide), BitVec.add_assoc, bv_ofNat_add]
    obtain ⟨v4, st4, cyc4, hst4_le, hcyc4_le, hst4, hv4pc, hreg4, _, hv4_14, hmem4, hbuf4, hdig4, hpres4⟩ :=
      pairRange_run hlp gd.pos nds hnds f 0 rfl hrl.1 hrl.2 32 189 N 2 (by decide) (by decide)
        (fun j h1 h2 => dag_match_tail4 f j h1 h2) v3' hcTail4 hv3'pc
        (by rw [hv3', MachineState.getReg_setPC]; exact hv3_13)
        (by rw [hv3', MachineState.getReg_setPC]; exact hv3_14)
        (hbuf3.of_frame (rs := [])
          (by rw [hv3', MachineState.getReg_setPC]) (by rw [hv3', MachineState.getReg_setPC])
          (by rw [hv3', MachineState.getReg_setPC]) (fun _ _ => by rw [hv3', MachineState.getMem_setPC])
          (fun _ h => by cases h))
        (fun j hj => (nodes_frame_dag (nodes_frame_dag hnodes_v1' hmem2) hmem3 j hj).of_memEqOutside
          (ranges := []) (fun _ _ => by rw [hv3', MachineState.getMem_setPC])
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    have hreg_su3 : RegsPreserved [.x5, .x6, .x7] s u3 := hreg0.trans hreg_u3 (by decide) (by decide)
    have hreg_sv1 : RegsPreserved leafClob s v1 := hreg_su3.trans hreg1 (by decide) (fun _ h => h)
    apply finalize v4 (9 + 1 + 2 + 1 + st1 + 3 + st2 + st3 + 1 + st4)
      (9 + 1 + 2 + 1 + cyc1 + 3 + cyc2 + cyc3 + 1 + cyc4) (by omega) (by omega)
      ((((((((((Steps.of_eq hst0 (by simp [symSeg3DispPre.res]) (by simp [symSeg3DispPre.res])).trans
        (Steps.of_eq hstH0 (by simp [symSeg3H0.res]) (by simp [symSeg3H0.res]))).trans
        (Steps.of_eq hstH3 (by simp [symSeg3H3.res]) (by simp [symSeg3H3.res]))).trans
        (Steps.of_eq hstHs (by simp [symSeg3Hs.res]) (by simp [symSeg3Hs.res]))).trans hst1).trans
        (Steps.of_eq hstMid (by simp [symSeg3R12Mid.res]) (by simp [symSeg3R12Mid.res]))).trans hst2).trans
        hst3).trans hstJ).trans hst4)
      hv4pc
      (((((hreg_sv1.trans hregMid (fun _ h => h) (by decide)).trans hreg2 (fun _ h => h) (fun _ h => h)).trans
        hreg3 (fun _ h => h) (fun _ h => h)).trans (setPC_regsPreserved _ v3 _) (fun _ h => h) (fun _ h => h)).trans
        hreg4 (fun _ h => h) (fun _ h => h))
      hv4_14
      (fun a ha => by
        rw [hmem_widen hmem4 a ha, hv3', MachineState.getMem_setPC, hmem_widen hmem3 a ha,
          hmem_widen hmem2 a ha, hmemMid a, hmem_widen hmem1 a ha,
          hmem_u3 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; have := ha (0x1820, 0x1830) (by simp); omega),
          hmem0 a])
      hbuf4
    intro j hj
    have hsi : slotIndex gd.pos j < 36 := ((slot_order_spec gd.pos.flags (slot_mod_spec gd.pos).1).1 j hj).1
    by_cases h14 : j < 14
    · rw [hpres4 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
        hv3', MachineState.getMem_setPC,
        hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
        hpres2 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)), hmemMid]
      exact hdig1 j (Nat.zero_le _) h14
    · by_cases h16 : j < 16
      · rw [hpres4 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
          hv3', MachineState.getMem_setPC,
          hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega))]
        exact hdig2 j (by omega) h16
      · by_cases h32 : j < 32
        · rw [hpres4 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
            hv3', MachineState.getMem_setPC]
          exact hdig3 j (by omega) h32
        · exact hdig4 j (by omega) hj
  · -- ROUTE 3: h3(taken -> r3_pre) -> r3_pre [0..16) -> j s23 -> s23 [16..32) -> j tail4 -> tail4 [32..36)
    have hf_eq : f = 3 := Fin.ext hf3
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 61) := by
      simp only [hu1, SymState.toState_pc, symSeg3H0.res, E.eval, CmpOp.eval, hu0_6, hf3,
        show (BitVec.ofNat 64 3 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 60)) _ _ (by decide)
    have hstH3 := symRun_reloc symSeg3H3 indepSeg3H3 hcH3 u1 hu1pc
      (by simp [Result.obligs, symSeg3H3.res, Oblig.all])
    set u2 := symSeg3H3.res.st.toState u1
      (symSeg3H3.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with hu2
    have hregH3 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved presSeg3H3 u1 _
    have hmemH3 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 116) := by
      simp only [hu2, SymState.toState_pc, symSeg3H3.res, E.eval, CmpOp.eval,
        hregH0 .x6 (by decide), hu0_6, hf3]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 61)) _ _ (by decide)
    have hreg_u2 : RegsPreserved [.x5] u0 u2 := hregH0.trans hregH3 (by decide) (fun _ h => h)
    have hmem_u2 : ∀ a, u2.getMem a = u0.getMem a := fun a => (hmemH3 a).trans (hmemH0 a)
    have hnodes_u2 : ∀ j < 36, NodeAt u2 (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := fun j hj =>
      (hnodes0 j hj).of_memEqOutside (ranges := []) (fun a _ => hmem_u2 a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨v1, st1, cyc1, hst1_le, hcyc1_le, hst1, hv1pc, hreg1, hv1_13, hv1_14, hmem1, hbuf1, hdig1, _⟩ :=
      pairRange_run hlp gd.pos nds hnds f 3 rfl hrl.1 hrl.2 0 116 N 8 (by decide) (by decide)
        (fun j _ _ => by rw [hf_eq]; exact ⟨rfl, rfl⟩) u2 hcR3Pre hu2pc
        (by rw [hreg_u2 .x13 (by decide), hu0_13]) (by rw [hreg_u2 .x14 (by decide), hu0_14])
        (hbuf0.of_frame (rs := []) (hreg_u2 .x15 (by decide)) (hreg_u2 .x16 (by decide))
          (hreg_u2 .x17 (by decide)) (fun a _ => hmem_u2 a) (fun _ h => by cases h))
        hnodes_u2
    have hstJ1 := Steps.of_j (by rw [hcJS23.fetch v1 hv1pc, decode_seg3_j_s23])
    set v1' := v1.setPC (v1.pc + signExtend21 (0x1fff3c#21)) with hv1'
    have hv1'pc : v1'.pc = base + BitVec.ofNat 64 (4 * 91) := by
      rw [hv1']; dsimp only [MachineState.setPC]; rw [hv1pc, BitVec.add_assoc]; rfl
    obtain ⟨v2, st2, cyc2, hst2_le, hcyc2_le, hst2, hv2pc, hreg2, hv2_13, hv2_14, hmem2, hbuf2, hdig2, hpres2⟩ :=
      pairRange_run hlp gd.pos nds hnds f 2 rfl hrl.1 hrl.2 16 91 N 8 (by decide) (by decide)
        (fun j h1 h2 => by rw [hf_eq]; exact dag_match_s23 j h1 h2) v1' hcS23 hv1'pc
        (by rw [hv1', MachineState.getReg_setPC]; exact hv1_13)
        (by rw [hv1', MachineState.getReg_setPC]; exact hv1_14)
        (hbuf1.of_frame (rs := [])
          (by rw [hv1', MachineState.getReg_setPC]) (by rw [hv1', MachineState.getReg_setPC])
          (by rw [hv1', MachineState.getReg_setPC]) (fun _ _ => by rw [hv1', MachineState.getMem_setPC])
          (fun _ h => by cases h))
        (fun j hj => (nodes_frame_dag hnodes_u2 hmem1 j hj).of_memEqOutside
          (ranges := []) (fun _ _ => by rw [hv1', MachineState.getMem_setPC])
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    have hstJ2 := Steps.of_j (by rw [hcJTail4.fetch v2 hv2pc, decode_seg3_j_tail4])
    set v2' := v2.setPC (v2.pc + signExtend21 (BitVec.ofNat 21 296)) with hv2'
    have hv2'pc : v2'.pc = base + BitVec.ofNat 64 (4 * 189) := by
      rw [hv2']; dsimp only [MachineState.setPC]; rw [hv2pc, signExtend21_ofNat_lt (by decide), BitVec.add_assoc, bv_ofNat_add]
    obtain ⟨v3, st3, cyc3, hst3_le, hcyc3_le, hst3, hv3pc, hreg3, _, hv3_14, hmem3, hbuf3, hdig3, hpres3⟩ :=
      pairRange_run hlp gd.pos nds hnds f 0 rfl hrl.1 hrl.2 32 189 N 2 (by decide) (by decide)
        (fun j h1 h2 => dag_match_tail4 f j h1 h2) v2' hcTail4 hv2'pc
        (by rw [hv2', MachineState.getReg_setPC]; exact hv2_13)
        (by rw [hv2', MachineState.getReg_setPC]; exact hv2_14)
        (hbuf2.of_frame (rs := [])
          (by rw [hv2', MachineState.getReg_setPC]) (by rw [hv2', MachineState.getReg_setPC])
          (by rw [hv2', MachineState.getReg_setPC]) (fun _ _ => by rw [hv2', MachineState.getMem_setPC])
          (fun _ h => by cases h))
        (fun j hj => (nodes_frame_dag (fun i hi => (nodes_frame_dag hnodes_u2 hmem1 i hi).of_memEqOutside
          (ranges := []) (fun _ _ => by rw [hv1', MachineState.getMem_setPC])
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)) hmem2 j hj).of_memEqOutside
          (ranges := []) (fun _ _ => by rw [hv2', MachineState.getMem_setPC])
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    have hreg_su2 : RegsPreserved [.x5, .x6, .x7] s u2 := hreg0.trans hreg_u2 (by decide) (by decide)
    have hreg_sv1 : RegsPreserved leafClob s v1 := hreg_su2.trans hreg1 (by decide) (fun _ h => h)
    apply finalize v3 (9 + 1 + 2 + st1 + 1 + st2 + 1 + st3) (9 + 1 + 2 + cyc1 + 1 + cyc2 + 1 + cyc3)
      (by omega) (by omega)
      ((((((((Steps.of_eq hst0 (by simp [symSeg3DispPre.res]) (by simp [symSeg3DispPre.res])).trans
        (Steps.of_eq hstH0 (by simp [symSeg3H0.res]) (by simp [symSeg3H0.res]))).trans
        (Steps.of_eq hstH3 (by simp [symSeg3H3.res]) (by simp [symSeg3H3.res]))).trans hst1).trans
        hstJ1).trans hst2).trans hstJ2).trans hst3)
      hv3pc
      ((((hreg_sv1.trans (setPC_regsPreserved _ v1 _) (fun _ h => h) (fun _ h => h)).trans
        hreg2 (fun _ h => h) (fun _ h => h)).trans
        (setPC_regsPreserved _ v2 _) (fun _ h => h) (fun _ h => h)).trans
        hreg3 (fun _ h => h) (fun _ h => h))
      hv3_14
      (fun a ha => by
        rw [hmem_widen hmem3 a ha, hv2', MachineState.getMem_setPC, hmem_widen hmem2 a ha,
          hv1', MachineState.getMem_setPC, hmem_widen hmem1 a ha, hmem_u2 a, hmem0 a])
      hbuf3
    intro j hj
    have hsi : slotIndex gd.pos j < 36 := ((slot_order_spec gd.pos.flags (slot_mod_spec gd.pos).1).1 j hj).1
    by_cases h16 : j < 16
    · rw [hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
        hv2', MachineState.getMem_setPC,
        hpres2 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
        hv1', MachineState.getMem_setPC]
      exact hdig1 j (Nat.zero_le _) h16
    · by_cases h32 : j < 32
      · rw [hpres3 _ hsi (fun i hi1 hi2 => slotIndex_ne_of_ne gd.pos (by omega) hj (by omega)),
          hv2', MachineState.getMem_setPC]
        exact hdig2 j (by omega) h32
      · exact hdig3 j (by omega) hj

/-! ============================================================================
    SECTION 5: Stage 4 (Horner Small Digits) & Stage 5 (Emit + Flush + Return)
    ============================================================================ -/

/-- All 179 small digits stored as u64s at `0x1a20 + 8 * k`. -/
def AllSmallDigsAt (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ k < 179, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * k)) =
    BitVec.ofNat 64 ((smallDigits p).getD k 0)

theorem smallDigits_len (p : ParsedSig) : (smallDigits p).length = 179 := by
  simp [smallDigits, N_CHAINS, N_MERKLE]

theorem smallRad_pos : ∀ r ∈ smallRad, 0 < r := by decide
theorem smallRad_lt2048 : ∀ r ∈ smallRad, r < 2048 := by decide
theorem pathQuads_prod_lt : ∀ q < 9, ((smallRad.drop (143 + 4 * q)).take 4).prod < 2 ^ 30 := by decide
theorem h1_prod_lt : ((smallRad.drop 7).take 4).prod < 2 ^ 30 := by decide
theorem h0_prod_lt : (smallRad.take 7).prod < 2 ^ 30 := by decide
theorem chains_rad_eq : ∀ j < 33, (smallRad.drop (11 + 4 * j)).take 4 = [135, 135, 135, 135] := by decide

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

/-! ### Stage 4: Zeroing 38 limbs -/

shrincs_block symSeg4ZeroPre := symRun {} seg4_zero_pre 0x1000#64 8
private theorem indepSeg4ZeroPre : allPcIndep seg4_zero_pre = true := rfl
private theorem presSeg4ZeroPre : regFilePreserved [.x5, .x6] symSeg4ZeroPre.res.st.regs = true := rfl

theorem stage4_zero_run {im : Image} {base : Word}
    (hcZ : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4)) seg4_zero)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4)) :
    ∃ t, Steps im s 118 118 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 202) ∧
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

/-! ### Stage 4: Parametric Horner steps and groups -/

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
    (hcur_lt : cur + 4 * rs.length - 1 < IDX_MULADD)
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
  -- Step 1: LD x11, 8*(st + L - 1)(x14)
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
  -- Step 2: hornerSteps on dropLast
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
  -- Step 3: encLI31 x10 rs.prod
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
  -- Step 4: callAt mulIdx IDX_MULADD
  have hcCall' : CodeAt im (base + BitVec.ofNat 64 (4 * mulIdx)) [callAt mulIdx IDX_MULADD] :=
    CodeAt.of_eq_pc hcCall (by rw [show cur + (1 + 4 * rs.dropLast.length + 2) = mulIdx by simp only [mulIdx]; omega])
  have hst4 := step_callAt (cur := mulIdx) (tgt := IDX_MULADD) (by omega)
    (by unfold IDX_MULADD; omega) hcCall' u3 hu3pc
  set u4 := (u3.setReg .x31 (base + BitVec.ofNat 64 (4 * (mulIdx + 1)))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_MULADD)) with hu4
  have hreg4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31] u3 u4 :=
    (setReg_regsPreserved (clob := [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x31]) (by decide) u3 _).trans
      (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  -- Step 5: muladd_run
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
    exact bv_ret_base_align hcCall' (by unfold IDX_MULADD at hcur_lt; omega) (cur + 4 * L)
      (by unfold IDX_MULADD at hcur_lt; omega)
  refine ⟨t, ls',
    Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5)
      (by simp only [List.length_dropLast]; omega)
      (by simp only [List.length_dropLast]; omega),
    htpc',
    (((hreg1.trans hreg2 (fun _ h => h) (by decide)).trans hreg3 (fun _ h => h) (fun _ h => h)).trans
      hreg4 (fun _ h => h) (fun _ h => h)).trans hreg5 (fun _ h => h) (by decide),
    fun a ha => (hmem5 a ha).trans (hmem_u4 a),
    hls', hof'⟩

/-! ### Stage 4: `horner4Call_run`, 9 path quads, 33 chain quads, `h1` & `h0` -/

theorem smallRad_drop7_lt256 : ∀ r ∈ smallRad.drop 7, r < 256 := by decide

theorem horner4Call_run {im : Image} {base : Word}
    (hlp : HelpersAt im base) (p : ParsedSig) (henc : Encodable p)
    (st cur : Nat) (hst7 : 7 ≤ st) (hst : st + 4 ≤ 179) (hcur : cur + 2 < IDX_HORNER4)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) (horner4CallCode ((smallRad.drop st).take 4) cur))
    (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st))
    (hdigs : AllSmallDigsAt s p) (hls : Limbs38At s ls)
    (hof : FracCodec.ofLimbs ls =
      FracCodec.encode (smallRad.drop (st + 4)) ((smallDigits p).drop (st + 4))) :
    ∃ t ls', Steps im s 373 505 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (cur + 3)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (st - 4)) ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' =
        FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) := by
  set rs := (smallRad.drop st).take 4
  set ds := ((smallDigits p).drop st).take 4
  have hrlen : rs.length = 4 := by simp [rs, List.length_take, List.length_drop, smallRad_length]; omega
  have hdlen : ds.length = 4 := by simp [ds, List.length_take, List.length_drop, smallDigits_len]; omega
  set r0 := rs.getD 0 0; set r1 := rs.getD 1 0; set r2 := rs.getD 2 0; set r3 := rs.getD 3 0
  set d0 := (smallDigits p).getD st 0; set d1 := (smallDigits p).getD (st + 1) 0
  set d2 := (smallDigits p).getD (st + 2) 0; set d3 := (smallDigits p).getD (st + 3) 0
  have hrs_eq : rs = [r0, r1, r2, r3] := by
    apply List.ext_getElem (by simp [hrlen])
    intro i hi1 hi2
    have hi4 : i < 4 := by simpa using hi2
    interval_cases i <;> simp [r0, r1, r2, r3, List.getD_eq_getElem, hrlen]
  have hds_eq : ds = [d0, d1, d2, d3] := by
    apply List.ext_getElem (by simp [hdlen])
    intro i hi1 hi2
    have hi4 : i < 4 := by simpa using hi2
    rw [List.getElem_take, List.getElem_drop]
    interval_cases i
    · simp only [Nat.add_zero, List.getElem_cons_zero, d0]
      exact (List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega)).symm
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, d1]
      exact (List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega)).symm
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, d2]
      exact (List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega)).symm
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, d3]
      exact (List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega)).symm
  have hr_lt : ∀ r ∈ [r0, r1, r2, r3], r < 256 := by
    intro r hr
    rw [← hrs_eq] at hr
    have hm1 : r ∈ smallRad.drop st := List.mem_of_mem_take hr
    have hm2 : r ∈ smallRad.drop 7 := by
      have hdrop : smallRad.drop st = (smallRad.drop 7).drop (st - 7) := by
        rw [List.drop_drop, show 7 + (st - 7) = st by omega]
      rw [hdrop] at hm1; exact List.mem_of_mem_drop hm1
    exact smallRad_drop7_lt256 r hm2
  have hr0 : r0 < 256 := hr_lt r0 (by simp)
  have hr1 : r1 < 256 := hr_lt r1 (by simp)
  have hr2 : r2 < 256 := hr_lt r2 (by simp)
  have hr3 : r3 < 256 := hr_lt r3 (by simp)
  have hq_lt : encQuad rs < 2 ^ 32 := by
    rw [hrs_eq]; unfold encQuad; simp only [List.getD_cons_zero, List.getD_cons_succ]; omega
  unfold horner4CallCode at hc
  obtain ⟨hcLi, hcCall⟩ := CodeAt.split hc (len := 2) rfl
  obtain ⟨w, s1, hw_mod⟩ := step_li32 (rd := 5#5) (by decide) hq_lt hcLi s hpc
  set u1 := (s.setReg .x5 w).setPC (base + BitVec.ofNat 64 (4 * cur) + 8#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (cur + 2)) := by
    rw [hu1]; dsimp only [MachineState.setPC]; rw [show (8#64 : Word) = BitVec.ofNat 64 (4 * 2) from rfl, pc_add_off]
  have s2 := step_call30At hcur (by unfold IDX_HORNER4; omega) hcCall u1 hu1pc
  set u2 := (u1.setReg .x30 (base + BitVec.ofNat 64 (4 * (cur + 3)))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_HORNER4)) with hu2
  have hreg_u1 : RegsPreserved [.x5] s u1 :=
    (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hreg_u2' : RegsPreserved [.x30] u1 u2 :=
    (setReg_regsPreserved (by decide) u1 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hreg_u2 : RegsPreserved [.x5, .x30] s u2 := hreg_u1.trans hreg_u2' (by decide) (by decide)
  have hmem_u2 : ∀ a, u2.getMem a = s.getMem a := fun _ => rfl
  have hval : FracCodec.valid [r0, r1, r2, r3] [d0, d1, d2, d3] = true := by
    rw [← hrs_eq, ← hds_eq]; exact valid_take (valid_drop (smallDigits_valid henc) st) 4
  have hsplit := encode_drop_split p st 4 hst
  change FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) =
    FracCodec.encode (smallRad.drop (st + 4)) ((smallDigits p).drop (st + 4)) * rs.prod +
    FracCodec.encode rs ds at hsplit
  rw [hrs_eq, hds_eq] at hsplit
  have hfit : FracCodec.ofLimbs ls * [r0, r1, r2, r3].prod +
      FracCodec.encode [r0, r1, r2, r3] [d0, d1, d2, d3] < 2 ^ 1216 := by
    rw [hof, ← hsplit]; exact lt_trans (encode_drop_lt henc st) pow_small_lt_1216
  obtain ⟨t, ls', hst3, htpc, hreg3, ht12, hmem3, hls', hof'⟩ :=
    horner4_run hlp u2 rfl ls ⟨hls.1, hls.2.1, fun i hi => by rw [hmem_u2]; exact hls.2.2 i hi⟩
      st hst r0 r1 r2 r3 d0 d1 d2 d3 hr0 hr1 hr2 hr3 hval hfit
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hw_mod, hrs_eq])
      (by rw [hreg_u2 .x12 (by decide), hx12])
      (by rw [hmem_u2]; exact hdigs st (by omega))
      (by rw [hmem_u2]; exact hdigs (st + 1) (by omega))
      (by rw [hmem_u2]; exact hdigs (st + 2) (by omega))
      (by rw [hmem_u2]; exact hdigs (st + 3) (by omega))
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (cur + 3)) := by
    rw [htpc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hcCall (by unfold IDX_HORNER4 at hcur; omega) (cur + 3)
      (by unfold IDX_HORNER4 at hcur; omega)
  refine ⟨t, ls', (s1.trans s2).trans hst3, htpc',
    hreg_u2.trans hreg3 (by decide) (by decide),
    by rw [ht12]; congr 1; omega,
    fun a ha => (hmem3 a ha).trans (hmem_u2 a),
    hls', by rw [hof', hof, ← hsplit]⟩

shrincs_block symSeg4X12 := symRun {} seg4_x12_init 0x1000#64 4
private theorem indepSeg4X12 : allPcIndep seg4_x12_init = true := rfl
private theorem presSeg4X12 : regFilePreserved [.x12] symSeg4X12.res.st.regs = true := rfl

shrincs_block symSeg4ChainsTail := symRun {} seg4_chains_tail 0x1000#64 6
private theorem indepSeg4ChainsTail : allPcIndep seg4_chains_tail = true := rfl
private theorem presSeg4ChainsTail : regFilePreserved [.x6] symSeg4ChainsTail.res.st.regs = true := rfl

theorem pathQuads_run {im : Image} {base : Word}
    (hlp : HelpersAt im base) (p : ParsedSig) (henc : Encodable p) :
    ∀ (n : Nat) (_hn : n ≤ 9) (ls : List Nat) (s : MachineState),
      CodeAt im (base + BitVec.ofNat 64 (4 * 203)) (pathQuadsCode n) →
      s.pc = base + BitVec.ofNat 64 (4 * 203) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 175) →
      AllSmallDigsAt s p →
      Limbs38At s ls →
      FracCodec.ofLimbs ls = 0 →
      ∃ t ls', Steps im s (373 * n) (505 * n) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (203 + 3 * n)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
        t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (175 - 4 * n)) ∧
        MemEqOutside [(0x1800, 0x1930)] s t ∧
        Limbs38At t ls' ∧
        FracCodec.ofLimbs ls' =
          FracCodec.encode (smallRad.drop (179 - 4 * n)) ((smallDigits p).drop (179 - 4 * n)) := by
  intro n
  induction n with
  | zero =>
    intro _ ls s _ hpc hx12 _ hls h0
    refine ⟨s, ls, Steps.refl _, by simpa using hpc, RegsPreserved.refl _ _, hx12,
      MemEqOutside.refl _ _, hls, ?_⟩
    rw [h0]
    have hd : smallRad.drop 179 = [] := List.drop_eq_nil_of_le (by rw [smallRad_length])
    simp [hd]
  | succ n ih =>
    intro hn ls s hc hpc hx12 hdigs hls h0
    unfold pathQuadsCode at hc
    obtain ⟨hcPre, hcLast⟩ := CodeAt.split hc (len := 3 * n) (pathQuadsCode_len n)
    obtain ⟨u, ls1, hst1, hupc, hreg1, hu12, hmem1, hls1, hof1⟩ :=
      ih (by omega) ls s hcPre hpc hx12 hdigs hls h0
    set q := 8 - n
    set st := 143 + 4 * q
    have hst_eq : st + 4 = 179 - 4 * n := by omega
    have hst_eq2 : st = 179 - 4 * (n + 1) := by omega
    have hst_eq3 : 175 - 4 * n = st := by omega
    have hst_eq4 : st - 4 = 175 - 4 * (n + 1) := by omega
    have hdigs_u : AllSmallDigsAt u p := fun k hk => by
      have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
      rw [hmem1 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
      exact hdigs k hk
    obtain ⟨t, ls2, hst2, htpc, hreg2, ht12, hmem2, hls2, hof2⟩ :=
      horner4Call_run hlp p henc st (203 + 3 * n) (by omega) (by omega) (by unfold IDX_HORNER4; omega)
        hcLast ls1 u hupc (by rw [hu12, hst_eq3]) hdigs_u hls1 (by rw [hof1, hst_eq])
    refine ⟨t, ls2,
      Steps.of_eq (hst1.trans hst2) (by omega) (by omega),
      by rw [htpc, show 203 + 3 * n + 3 = 203 + 3 * (n + 1) by omega],
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
      by rw [ht12, hst_eq4],
      hmem1.trans hmem2, hls2, by rw [hof2, hst_eq2]⟩

theorem stage4_chains_loop_run {im : Image} {base : Word}
    (hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 230)) seg4_chains_call)
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 233)) seg4_chains_tail)
    (hlp : HelpersAt im base) (p : ParsedSig) (henc : Encodable p) :
    ∀ (rem : Nat) (_hrem : rem < 33) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 230) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (11 + 4 * rem)) →
      s.getReg .x14 = 0x1a20#64 →
      AllSmallDigsAt s p →
      Limbs38At s ls →
      FracCodec.ofLimbs ls =
        FracCodec.encode (smallRad.drop (11 + 4 * (rem + 1))) ((smallDigits p).drop (11 + 4 * (rem + 1))) →
      ∃ t ls', Steps im s (375 * (rem + 1)) (507 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 235) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
        t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 7) ∧
        MemEqOutside [(0x1800, 0x1930)] s t ∧
        Limbs38At t ls' ∧
        FracCodec.ofLimbs ls' =
          FracCodec.encode (smallRad.drop 11) ((smallDigits p).drop 11) := by
  intro rem
  induction rem with
  | zero =>
    intro _ ls s hpc hx12 hx14 hdigs hls hof
    have hrad : (smallRad.drop 11).take 4 = [135, 135, 135, 135] := chains_rad_eq 0 (by decide)
    have hcCall' : CodeAt im (base + BitVec.ofNat 64 (4 * 230))
        (horner4CallCode ((smallRad.drop 11).take 4) 230) := by
      rw [hrad]; exact hcCall
    obtain ⟨u, ls', hst1, hupc, hreg1, hu12, hmem1, hls', hof'⟩ :=
      horner4Call_run hlp p henc 11 230 (by decide) (by decide) (by decide) hcCall' ls s hpc
        (by simpa using hx12) hdigs hls hof
    have hu14 : u.getReg .x14 = 0x1a20#64 := by rw [hreg1 .x14 (by decide), hx14]
    have hst2 := symRun_reloc symSeg4ChainsTail indepSeg4ChainsTail hcTail u hupc
      (by simp [Result.obligs, symSeg4ChainsTail.res, Oblig.all])
    set t := symSeg4ChainsTail.res.st.toState u
      (symSeg4ChainsTail.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 233)) - 0x1000#64)) with ht
    have hreg2 : RegsPreserved [.x6] u t := SymState.regsPreserved presSeg4ChainsTail u _
    have hmem2 : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 235) := by
      simp only [ht, SymState.toState_pc, symSeg4ChainsTail.res, E.eval, BinOp.eval, CmpOp.eval,
        hu12, hu14]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 233)) _ _ (by decide)
    refine ⟨t, ls',
      Steps.of_eq (hst1.trans hst2) (by simp [symSeg4ChainsTail.res]) (by simp [symSeg4ChainsTail.res]),
      htpc, hreg1.trans hreg2 (fun _ h => h) (by decide),
      by rw [hreg2 .x12 (by decide), hu12],
      fun a ha => (hmem2 a).trans (hmem1 a ha),
      ⟨hls'.1, hls'.2.1, fun i hi => by rw [hmem2]; exact hls'.2.2 i hi⟩, hof'⟩
  | succ rem' ih =>
    intro hrem ls s hpc hx12 hx14 hdigs hls hof
    set st := 11 + 4 * (rem' + 1)
    have hrad : (smallRad.drop st).take 4 = [135, 135, 135, 135] := chains_rad_eq (rem' + 1) hrem
    have hcCall' : CodeAt im (base + BitVec.ofNat 64 (4 * 230))
        (horner4CallCode ((smallRad.drop st).take 4) 230) := by
      rw [hrad]; exact hcCall
    obtain ⟨u, ls1, hst1, hupc, hreg1, hu12, hmem1, hls1, hof1⟩ :=
      horner4Call_run hlp p henc st 230 (by omega) (by omega) (by decide) hcCall' ls s hpc
        hx12 hdigs hls (by rwa [show st + 4 = 11 + 4 * (rem' + 1 + 1) by omega])
    have hu14 : u.getReg .x14 = 0x1a20#64 := by rw [hreg1 .x14 (by decide), hx14]
    have hst2 := symRun_reloc symSeg4ChainsTail indepSeg4ChainsTail hcTail u hupc
      (by simp [Result.obligs, symSeg4ChainsTail.res, Oblig.all])
    set s' := symSeg4ChainsTail.res.st.toState u
      (symSeg4ChainsTail.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 233)) - 0x1000#64)) with hs'
    have hreg2 : RegsPreserved [.x6] u s' := SymState.regsPreserved presSeg4ChainsTail u _
    have hmem2 : ∀ a, s'.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    have hne : (BitVec.ofNat 64 (0x1a20 + 8 * (st - 4)) != (0x1a20#64 : Word) + 56#64) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq; have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega), show ((0x1a20#64 : Word) + 56#64).toNat = 0x1a58 from rfl] at this
      omega
    have hs'pc : s'.pc = base + BitVec.ofNat 64 (4 * 230) := by
      simp only [hs', SymState.toState_pc, symSeg4ChainsTail.res, E.eval, BinOp.eval, CmpOp.eval,
        hu12, hu14, hne, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 233)) _ _ (by decide)
    have hmem_step : MemEqOutside [(0x1800, 0x1930)] s s' := fun a ha => (hmem2 a).trans (hmem1 a ha)
    have hdigs' : AllSmallDigsAt s' p := fun k hk => by
      have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
      rw [hmem_step _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
      exact hdigs k hk
    obtain ⟨t, ls2, hst_tail, htpc, hreg_tail, ht12, hmem_tail, hls2, hof2⟩ :=
      ih (by omega) ls1 s' hs'pc
        (by rw [hreg2 .x12 (by decide), hu12]; congr 1)
        (by rw [hreg2 .x14 (by decide), hu14])
        hdigs' ⟨hls1.1, hls1.2.1, fun i hi => by rw [hmem2]; exact hls1.2.2 i hi⟩
        hof1
    refine ⟨t, ls2,
      Steps.of_eq ((hst1.trans hst2).trans hst_tail)
        (by simp [symSeg4ChainsTail.res]; omega)
        (by simp [symSeg4ChainsTail.res]; omega),
      htpc, (hreg1.trans hreg2 (fun _ h => h) (by decide)).trans hreg_tail (fun _ h => h) (fun _ h => h),
      ht12, hmem_step.trans hmem_tail, hls2, hof2⟩

theorem stage4_run {im : Image} {base : Word}
    (hc4 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4)) seg4) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4))
    (p : ParsedSig) (henc : Encodable p)
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hdigs : AllSmallDigsAt s p) :
    ∃ t ls, Steps im s 16600 22408 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p) := by
  unfold seg4 at hc4
  have hz_len : seg4_zero.length = 7 := rfl
  have hx_len : seg4_x12_init.length = 1 := rfl
  have hc_len : seg4_chains.length = 5 := rfl
  have hh1_len : seg4_h1.length = 3 := rfl
  obtain ⟨h5, hcH0⟩ := CodeAt.split hc4 (len := 43) (by
    simp only [List.length_append, hz_len, hx_len, pathQuadsCode_len, hc_len, hh1_len])
  obtain ⟨h4, hcH1⟩ := CodeAt.split h5 (len := 40) (by
    simp only [List.length_append, hz_len, hx_len, pathQuadsCode_len, hc_len])
  obtain ⟨h3, hcCh⟩ := CodeAt.split h4 (len := 35) (by
    simp only [List.length_append, hz_len, hx_len, pathQuadsCode_len])
  obtain ⟨h2, hcPQ⟩ := CodeAt.split h3 (len := 8) (by
    simp only [List.length_append, hz_len, hx_len])
  obtain ⟨hcZ, hcX12⟩ := CodeAt.split h2 (len := 7) hz_len
  -- 1. Zero 38 limbs
  obtain ⟨u1, hst1, hu1pc, hreg1, hmem1, hls1⟩ := stage4_zero_run hcZ s hpc
  have hu1_14 : u1.getReg .x14 = 0x1a20#64 := by rw [hreg1 .x14 (by decide), hx14]
  -- 2. Init x12 = x14 + 1400 = 0x1a20 + 8*175
  have hstX := symRun_reloc symSeg4X12 indepSeg4X12 hcX12 u1 hu1pc
    (by simp [Result.obligs, symSeg4X12.res, Oblig.all])
  set u1' := symSeg4X12.res.st.toState u1
    (symSeg4X12.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 202)) - 0x1000#64)) with hu1'
  have hregX : RegsPreserved [.x12] u1 u1' := SymState.regsPreserved presSeg4X12 u1 _
  have hmemX : ∀ a, u1'.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu1'pc : u1'.pc = base + BitVec.ofNat 64 (4 * 203) := by
    simp only [hu1', SymState.toState_pc, symSeg4X12.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 202)) _ _ (by decide)
  have hu1'_12 : u1'.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 175) := by
    simp [hu1', symSeg4X12.res, RegFile.get, E.eval, BinOp.eval, hu1_14]
  have hu1'_14 : u1'.getReg .x14 = 0x1a20#64 := by rw [hregX .x14 (by decide), hu1_14]
  have hdigs1 : AllSmallDigsAt u1' p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmemX, hmem1 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
    exact hdigs k hk
  -- 3. 9 path quads (179 -> 143)
  obtain ⟨u2, ls2, hst2, hu2pc, hreg2, hu2_12, hmem2, hls2, hof2⟩ :=
    pathQuads_run hlp p henc 9 le_rfl (List.replicate 38 0) u1' hcPQ hu1'pc hu1'_12 hdigs1
      ⟨hls1.1, hls1.2.1, fun i hi => by rw [hmemX]; exact hls1.2.2 i hi⟩ (by decide)
  have hdigs2 : AllSmallDigsAt u2 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem2 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
    exact hdigs1 k hk
  have hu2_14 : u2.getReg .x14 = 0x1a20#64 := by rw [hreg2 .x14 (by decide), hu1'_14]
  -- 4. 33 chain quads (143 -> 11)
  unfold seg4_chains at hcCh
  obtain ⟨hcCCall, hcCTail⟩ := CodeAt.split hcCh (len := 3) rfl
  obtain ⟨u3, ls3, hst3, hu3pc, hreg3, hu3_12, hmem3, hls3, hof3⟩ :=
    stage4_chains_loop_run hcCCall hcCTail hlp p henc 32 (by decide) ls2 u2 hu2pc hu2_12 hu2_14
      hdigs2 hls2 hof2
  have hdigs3 : AllSmallDigsAt u3 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem3 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
    exact hdigs2 k hk
  have hu3_14 : u3.getReg .x14 = 0x1a20#64 := by rw [hreg3 .x14 (by decide), hu2_14]
  -- 5. seg4_h1: digits 7..10 (11 -> 7)
  obtain ⟨u4, ls4, hst4, hu4pc, hreg4, _, hmem4, hls4, hof4⟩ :=
    horner4Call_run hlp p henc 7 235 (by decide) (by decide) (by decide) hcH1 ls3 u3 hu3pc hu3_12
      hdigs3 hls3 hof3
  have hdigs4 : AllSmallDigsAt u4 p := fun k hk => by
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [hmem4 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [ha]; omega)]
    exact hdigs3 k hk
  -- 6. seg4_h0: digits 0..6 (7 -> 0)
  set rs0 := smallRad.take 7
  set ds0 := (smallDigits p).take 7
  have hrs0_len : rs0.length = 7 := by simp [rs0, List.length_take, smallRad_length]
  have hds0_len : ds0.length = 7 := by simp [ds0, List.length_take, smallDigits_len]
  have hsp0 := encode_drop_split p 0 7 (by decide)
  simp only [List.drop_zero, Nat.zero_add] at hsp0
  obtain ⟨t, ls5, hst5, htpc, hreg5, hmem5, hls5, hof5⟩ :=
    hornerGroup_run hlp 0 238 rs0 ds0
      (by intro he; rw [he] at hrs0_len; cases hrs0_len) (by omega)
      (valid_take (smallDigits_valid henc) 7)
      (fun r hr => smallRad_lt2048 r (List.mem_of_mem_take hr))
      h0_prod_lt (by omega) (by unfold IDX_MULADD; omega) hcH0 ls4 u4 hu4pc hls4
      (by rw [hof4, ← hsp0]
          have := encode_drop_lt henc 0
          simp only [List.drop_zero] at this
          exact lt_trans this pow_small_lt_1216)
      (by rw [hreg4 .x14 (by decide), hu3_14])
      (fun j hj => by
        rw [Nat.zero_add, hdigs4 j (by omega)]
        apply congrArg (BitVec.ofNat 64)
        rw [List.getD_eq_getElem _ _ (by rw [smallDigits_len]; omega),
          List.getD_eq_getElem _ _ (by omega), List.getElem_take])
  have hmem1' : MemEqOutside [(0x1800, 0x1930)] s u1' := fun a ha => (hmemX a).trans (hmem1 a ha)
  have hreg1' : RegsPreserved [.x5, .x6, .x12] s u1' := hreg1.trans hregX (by decide) (by decide)
  refine ⟨t, ls5,
    Steps.of_eq (((((hst1.trans hstX).trans hst2).trans hst3).trans hst4).trans hst5)
      (by simp [symSeg4X12.res, hrs0_len])
      (by simp [symSeg4X12.res, hrs0_len]),
    by rw [htpc, hrs0_len],
    (((hreg1'.trans hreg2 (by decide) (fun _ h => h)).trans
      hreg3 (fun _ h => h) (fun _ h => h)).trans hreg4 (fun _ h => h) (fun _ h => h)).trans
      hreg5 (fun _ h => h) (by decide),
    (((hmem1'.trans hmem2).trans hmem3).trans hmem4).trans hmem5,
    hls5, by rw [hof5, hof4, ← hsp0]⟩

/-! ### Stage 5: Emit 1203-bit `small`, flush final word, return -/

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
    (hcLoop : CodeAt im (base + BitVec.ofNat 64 (4 * 270)) seg5_loop)
    (ls : List Nat) (N0 : Nat) :
    ∀ (rem idx : Nat) (_hsum : idx + (rem + 1) = 18) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 270) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1800 + 16 * idx) →
      s.getReg .x13 = 0x1920#64 →
      Limbs38At s ls →
      BitBuf s (OFF_SMALL + 64 * idx) (N0 + FracCodec.ofLimbs (ls.take (2 * idx)) * 2 ^ OFF_SMALL) →
      ∃ t, Steps im s (13 * (rem + 1)) (13 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 283) ∧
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
      (symSeg5Loop.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 270)) - 0x1000#64)) with ht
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
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * 270)) _ _ (by decide),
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
      (symSeg5Loop.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 270)) - 0x1000#64)) with hu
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
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 270) := by
      simp only [hu, SymState.toState_pc, symSeg5Loop.res, E.eval, BinOp.eval, CmpOp.eval,
        hx12, hx13, hadd16, hultT, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 270)) 0x1000#64 (BitVec.ofNat 64 (4 * 270)) (by decide)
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

theorem stage5_run {im : Image} {base : Word}
    (hc5 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG5)) seg5) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5))
    (p : ParsedSig) (henc : Encodable p)
    (ls : List Nat) (hls : Limbs38At s ls)
    (hof : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p))
    (N0 : Nat) (hbuf : BitBuf s OFF_SMALL N0)
    (hbits : ∀ k < OFF_SMALL, N0.testBit k = (encodeSig p).getLsbD k) :
    ∃ t k, k ≤ 258 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved leafClob s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      readBuffer t 80 S_BYTES = encodeSig p := by
  have hwc := wire_consts
  unfold seg5 at hc5
  obtain ⟨h5, hcRet⟩ := CodeAt.split hc5 (len := 24) rfl
  obtain ⟨h4, hcFlush⟩ := CodeAt.split h5 (len := 23) rfl
  obtain ⟨h3, hcCall⟩ := CodeAt.split h4 (len := 22) rfl
  obtain ⟨h2, hcLast⟩ := CodeAt.split h3 (len := 17) rfl
  obtain ⟨hcInit, hcLoop⟩ := CodeAt.split h2 (len := 4) rfl
  -- 1. seg5_init
  have hst1 := symRun_reloc symSeg5Init indepSeg5Init hcInit s hpc
    (by simp [Result.obligs, symSeg5Init.res, Oblig.all])
  set u1 := symSeg5Init.res.st.toState s
    (symSeg5Init.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG5)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x12, .x13] s u1 := SymState.regsPreserved presSeg5Init s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 270) := by
    simp only [hu1, SymState.toState_pc, symSeg5Init.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG5)) _ _ (by decide)
  -- 2. seg5_loop (18 iterations)
  obtain ⟨u2, hst2, hu2pc, hreg2, hu2_12, hmem2, hbuf2⟩ :=
    stage5_loop_run hcLoop ls N0 17 0 rfl u1 hu1pc
      (by simp [hu1, symSeg5Init.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu1, symSeg5Init.res, RegFile.get, E.eval, BinOp.eval])
      ⟨hls.1, hls.2.1, fun i hi => by rw [hmem1]; exact hls.2.2 i hi⟩
      (by
        simpa using hbuf.of_frame (rs := []) (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide))
          (hreg1 .x17 (by decide)) (fun a _ => hmem1 a) (fun _ h => by cases h))
  -- 3. seg5_last
  have hobl3 : symSeg5Last.res.obligs u2 := by
    simp only [Result.obligs, symSeg5Last.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu2_12, BitVec.add_zero, and_true]
    exact ⟨by decide, by decide⟩
  have hst3 := symRun_reloc symSeg5Last indepSeg5Last hcLast u2 hu2pc hobl3
  set u3 := symSeg5Last.res.st.toState u2
    (symSeg5Last.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 283)) - 0x1000#64)) with hu3
  have hreg3 : RegsPreserved [.x6, .x11, .x12] u2 u3 := SymState.regsPreserved presSeg5Last u2 _
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 288) := by
    simp only [hu3, SymState.toState_pc, symSeg5Last.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 283)) _ _ (by decide)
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
  -- 4. callAt 288 IDX_EMIT_VAR + emit_var_run
  have hst4 := step_callAt (cur := 288) (tgt := IDX_EMIT_VAR) (by decide) (by decide) hcCall u3 hu3pc
  set u4 := (u3.setReg .x31 (base + BitVec.ofNat 64 (4 * 289))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) with hu4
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
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * 289) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hcFlush (by decide) 289 (by decide)
  set N_final := N0 + FracCodec.encode smallRad (smallDigits p) * 2 ^ OFF_SMALL
  have hNf_eq : N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL +
      (BitVec.ofNat 64 (l36 + l37 * 2 ^ 32)).toNat * 2 ^ (OFF_SMALL + 1152) = N_final := by
    rw [bv_ofNat_toNat_of_lt (lt_trans hhi_lt51 (by decide)),
      show N_final = N0 + FracCodec.ofLimbs ls * 2 ^ OFF_SMALL by rw [hof], hls_split,
      Nat.mul_comm (2 ^ 1152) (l36 + l37 * 2 ^ 32)]
    exact nat_append_pow_eq N0 (FracCodec.ofLimbs (ls.take 36)) (l36 + l37 * 2 ^ 32) OFF_SMALL 1152
  have hP22032 : OFF_SMALL + 1152 + 51 = 22032 := by omega
  rw [hP22032, hNf_eq] at hbuf5
  -- 5. seg5_flush (`sd x16, 0(x15)` at word 344 = 2832)
  have hu5_15 : u5.getReg .x15 = 2832#64 := hbuf5.dst
  have hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (N_final / 2 ^ (64 * 344)) := by
    rw [hbuf5.acc, show 22032 / 64 = 344 from rfl]
  have hobl6 : symSeg5Flush.res.obligs u5 := by
    simp only [Result.obligs, symSeg5Flush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu5_15, BitVec.add_zero, and_true]
    decide
  have hst6 := symRun_reloc symSeg5Flush indepSeg5Flush hcFlush u5 hu5pc' hobl6
  set u6 := symSeg5Flush.res.st.toState u5
    (symSeg5Flush.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * 289)) - 0x1000#64)) with hu6
  have hreg6 : RegsPreserved [] u5 u6 := SymState.regsPreserved presSeg5Flush u5 _
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 290) := by
    simp only [hu6, SymState.toState_pc, symSeg5Flush.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 289)) _ _ (by decide)
  have hmem6 : MemEqOutside [(80, 80 + S_BYTES)] u5 u6 := by
    apply SymState.memEqOutside u5 _
    intro kv hkv a ha
    have h0 := ha (80, 80 + S_BYTES) (by simp)
    simp only [symSeg5Flush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, hu5_15, BitVec.add_zero, show (2832#64 : Word).toNat = 2832 from rfl] at this
    omega
  -- 6. W_RET_RA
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
  refine ⟨t, 4 + 234 + 5 + 1 + k5 + 1 + 1, by omega,
    Steps.of_eq ((((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7)
      (by simp [symSeg5Init.res, symSeg5Last.res, symSeg5Flush.res])
      (by simp [symSeg5Init.res, symSeg5Last.res, symSeg5Flush.res]),
    by rw [ht]; change u6.getReg .x1 &&& ~~~1#64 = _; rw [hu6_x1],
    hreg_all, hmem_all, readBuffer_of_words hwords hbits_final⟩

end RvsPackP

/-! ============================================================================
    SECTION 6: Public Exports (`packCode`, `pack_fits`, `pack_run`)
    ============================================================================ -/

/-- Relocatable pure-RV64IM signature packer (942 instructions, no rodata, no stack). -/
def packCode : List (BitVec 32) := RvsPackP.packCodeImpl

theorem pack_fits : packCode.length ≤ 40000 := by
  rw [packCode, RvsPackP.packCodeImpl_len]; decide

theorem pack_run {im : Image} {pc : Word} (h : CodeAt im pc packCode) : PackSpec im pc := by
  intro s p nds gd hpc henc hnds hpf _hro hpm hdig _hsp
  have hwc : S_BYTES = 2754 ∧ OFF_CHAIN = 91 ∧ OFF_TOP = 16184 ∧ OFF_CARRY = 16264 ∧
      OFF_STREAM = 16684 ∧ OFF_SMALL = 20829 ∧ AUTH0_LO = 105 ∧ N_MERKLE = 36 ∧
      STREAM_BITS = 4145 := by decide
  -- Split `CodeAt im pc packCode` into the 7 modular segments without unfolding instructions
  have h' : CodeAt im (pc + BitVec.ofNat 64 (4 * 0)) RvsPackP.packCodeImpl := by
    simpa [packCode] using h
  unfold RvsPackP.packCodeImpl at h'
  obtain ⟨p5, hc6⟩ := RvsPackP.CodeAt.split h' (len := 291) (by
    simp only [List.length_append, RvsPackP.seg0_len, RvsPackP.seg1_len, RvsPackP.seg2_len,
      RvsPackP.seg3_len, RvsPackP.seg4_len, RvsPackP.seg5_len])
  obtain ⟨p4, hc5⟩ := RvsPackP.CodeAt.split p5 (len := 266) (by
    simp only [List.length_append, RvsPackP.seg0_len, RvsPackP.seg1_len, RvsPackP.seg2_len,
      RvsPackP.seg3_len, RvsPackP.seg4_len])
  obtain ⟨p3, hc4⟩ := RvsPackP.CodeAt.split p4 (len := 195) (by
    simp only [List.length_append, RvsPackP.seg0_len, RvsPackP.seg1_len, RvsPackP.seg2_len,
      RvsPackP.seg3_len])
  obtain ⟨p2, hc3⟩ := RvsPackP.CodeAt.split p3 (len := 51) (by
    simp only [List.length_append, RvsPackP.seg0_len, RvsPackP.seg1_len, RvsPackP.seg2_len])
  obtain ⟨p1, hc2⟩ := RvsPackP.CodeAt.split p2 (len := 28) (by
    simp only [List.length_append, RvsPackP.seg0_len, RvsPackP.seg1_len])
  obtain ⟨hc0', hc1⟩ := RvsPackP.CodeAt.split p1 (len := 10) RvsPackP.seg0_len
  have hc0 : CodeAt im pc RvsPackP.seg0 := by simpa using hc0'
  have hlp : RvsPackP.HelpersAt im pc := RvsPackP.helpersAt_of_seg6 hc6
  -- Stage 0: init bit buffer + emit 91-bit salt
  obtain ⟨s1, k0, hk0, hst0, hs1pc, hreg0, hs1_14, hmem0, hbuf1⟩ :=
    RvsPackP.stage0_run hc0 hlp s hpc p nds hpm
  -- Transport `PackMem` across Stage 0 writes `[(80, 2834)]`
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
  -- Stage 1: 133 chain nodes
  obtain ⟨s2, k1, N2, hk1, hst1, hs2pc, hreg1, hs2_13, hs2_14, hmem1, hbuf2, hbits2, hdigs_ch⟩ :=
    RvsPackP.stage1_run hc1 hlp s1 hs1pc p nds hpm1 hs1_14 hbuf1
  -- Stage 2: top remainder + 4 carried remainders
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
  -- Stage 3: 36 path nodes (route dispatch + packed stream + high digits)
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
    RvsPackP.stage3_run hc3 hlp s3 hs3pc p nds gd hnds hpf hdig3 hnodes3 hs3_13 hs3_14 N3 hbuf3 hbits3
  -- Assemble `AllSmallDigsAt s4 p` from nonces (0..4), top/carries (5..9), chains (10..142), path highs (143..178)
  have hdigs4 : RvsPackP.AllSmallDigsAt s4 p := by
    intro k hk
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    by_cases h5 : k < 5
    · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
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
      · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)]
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
        · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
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
  -- Stage 4: Horner encoding of 179 small digits into 38 u32 limbs
  obtain ⟨s5, ls, hst4, hs5pc, hreg4, hmem4, hls5, hof5⟩ :=
    RvsPackP.stage4_run hc4 hlp s4 hs4pc p henc hs4_14 hdigs4
  have hbuf5 : RvsPackP.BitBuf s5 OFF_SMALL N4 :=
    hbuf4.of_frame (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide)) hmem4
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; omega)
  -- Stage 5: emit 1203-bit `small`, flush word 344, return to `ra`
  obtain ⟨t, k5, hk5, hst5, htpc, hreg5, hmem5, hread⟩ :=
    RvsPackP.stage5_run hc5 hlp s5 hs5pc p henc ls hls5 hof5 N4 hbuf5 hbits4
  -- Combine all 6 stages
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
        rcases hr with rfl | rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1800, 0x1fd0) (by simp); omega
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
  exact ⟨t, k0 + k1 + k2 + k3 + 16600 + k5, k0 + k1 + k2 + cyc3 + 22408 + k5,
    by omega, by omega,
    ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5,
    ⟨htpc', hreg_all, hmem_final⟩, hread⟩

end ShrincsGolfCandidate.S2769.Machine
