import ShrincsGolfCandidate.Bgs4.Machine.SignAddresses
import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.SignBuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.BuildL3Leaf
import ShrincsGolfCandidate.Bgs4.Machine.SignBuildOneLeaf
import ShrincsGolfCandidate.Bgs4.Machine.SignSigCodec
import ShrincsGolfCandidate.Bgs4.Machine.SignUnrankWots

/-!
# Wave 9B (`S = 2,888 B`) signer HT phase — building blocks (`SignHtPre.lean`)

Covers `signCode[247..351)` (`0x13dc..0x157c`) building blocks:
- `htPre`: `sign_ht_loop` (`[248..307)`), branching on `gp == 3` (`L3_CACHE[512 + (leaf ^ 1)]`, 0 hashes)
  vs `gp < 3` (`call ht_build_one_leaf`), then computing `target_carry` and `HBUF` template.
- `hwTrial`, `hwSearch`: `sign_hwots_loop` (`[307..324)`), using fast `SignUnrankWots.checkHwotsCarry_spec`
  (`≤ 44` steps / `≤ 62` cycles, zero memory writes, never unranking on reject).
- `htTree`: `[344..347)` (`call ht_build_tree; j sh_layer_done` for `l < 3`, `call ht_sign_l3_leaf` for `l = 3`).
- `htTail`: `[347..351)` (`sh_layer_done` loop tail).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignHtPre

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignAddresses
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignUnrankWots
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Cache
open ShrincsGolfCandidate.Bgs4.Machine.BuildL3Leaf
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignBuildOneLeaf
open ShrincsGolfCandidate.Bgs4.Machine.SignBgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 0. `check_hwots_carry` cost parameters -/

def CHC_MAX_STEPS : Nat := 44
def CHC_MAX_CYCLES : Nat := 62

/-! ### 1. Code slices and blocks (`signCode[247..351)` = `0x13dc..0x157c`) -/

/-- `signCode[i, i + n)`. -/
def hb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block tSymLi      := symRun {} (hb 247 1)  0x1000#64 4
shrincs_block tSymPre1    := symRun {} (hb 248 16) 0x1000#64 25
shrincs_block tSymSibPre  := symRun {} (hb 264 2)  0x1000#64 6
shrincs_block tSymSibJ    := symRun {} (hb 267 1)  0x1000#64 4
shrincs_block tSymL3Sib   := symRun {} (hb 268 6)  0x1000#64 10
shrincs_block tSymPre2    := symRun {} (hb 274 33) 0x1000#64 45
shrincs_block tSymW       := symRun {} (hb 307 9)  0x1000#64 14
shrincs_block tSymMv      := symRun {} (hb 317 1)  0x1000#64 4
shrincs_block tSymBr1     := symRun {} (hb 319 1)  0x1000#64 4
shrincs_block tSymBr2     := symRun {} (hb 320 1)  0x1000#64 4
shrincs_block tSymNx      := symRun {} (hb 321 2)  0x1000#64 6
shrincs_block tSymJ       := symRun {} (hb 323 1)  0x1000#64 4
shrincs_block tSymOk0     := symRun {} (hb 324 2)  0x1000#64 6
shrincs_block tSymOk1     := symRun {} (hb 327 8)  0x1000#64 12
shrincs_block tSymOk2     := symRun {} (hb 335 9)  0x1000#64 14
shrincs_block tSymJDone   := symRun {} (hb 345 1)  0x1000#64 4
shrincs_block tSymPost    := symRun {} (hb 347 4)  0x1000#64 8

theorem tIndepLi     : allPcIndep (hb 247 1)  = true := rfl
theorem tIndepPre1   : allPcIndep (hb 248 16) = true := rfl
theorem tIndepSibPre : allPcIndep (hb 264 2)  = true := rfl
theorem tIndepSibJ   : allPcIndep (hb 267 1)  = true := rfl
theorem tIndepL3Sib  : allPcIndep (hb 268 6)  = true := rfl
theorem tIndepPre2   : allPcIndep (hb 274 33) = true := rfl
theorem tIndepW      : allPcIndep (hb 307 9)  = true := rfl
theorem tIndepMv     : allPcIndep (hb 317 1)  = true := rfl
theorem tIndepBr1    : allPcIndep (hb 319 1)  = true := rfl
theorem tIndepBr2    : allPcIndep (hb 320 1)  = true := rfl
theorem tIndepNx     : allPcIndep (hb 321 2)  = true := rfl
theorem tIndepJ      : allPcIndep (hb 323 1)  = true := rfl
theorem tIndepOk0    : allPcIndep (hb 324 2)  = true := rfl
theorem tIndepOk1    : allPcIndep (hb 327 8)  = true := rfl
theorem tIndepOk2    : allPcIndep (hb 335 9)  = true := rfl
theorem tIndepJDone  : allPcIndep (hb 345 1)  = true := rfl
theorem tIndepPost   : allPcIndep (hb 347 4)  = true := rfl

theorem tPresLi     : regFilePreserved [.x3] tSymLi.res.st.regs = true := rfl
theorem tPresPre1   : regFilePreserved [.x5, .x6, .x18, .x19, .x20, .x21, .x26, .x27]
    tSymPre1.res.st.regs = true := rfl
theorem tPresSibPre : regFilePreserved [.x9, .x22] tSymSibPre.res.st.regs = true := rfl
theorem tPresSibJ   : regFilePreserved [] tSymSibJ.res.st.regs = true := rfl
theorem tPresL3Sib  : regFilePreserved [.x5, .x6, .x15] tSymL3Sib.res.st.regs = true := rfl
theorem tPresPre2   : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x22, .x28, .x29]
    tSymPre2.res.st.regs = true := rfl
theorem tPresW      : regFilePreserved [.x5, .x6, .x10, .x11, .x12] tSymW.res.st.regs = true := rfl
theorem tPresMv     : regFilePreserved [.x10] tSymMv.res.st.regs = true := rfl
theorem tPresBr1    : regFilePreserved [] tSymBr1.res.st.regs = true := rfl
theorem tPresBr2    : regFilePreserved [] tSymBr2.res.st.regs = true := rfl
theorem tPresNx     : regFilePreserved [.x8] tSymNx.res.st.regs = true := rfl
theorem tPresJ      : regFilePreserved [] tSymJ.res.st.regs = true := rfl
theorem tPresOk0    : regFilePreserved [.x10, .x12] tSymOk0.res.st.regs = true := rfl
theorem tPresOk1    : regFilePreserved [.x5, .x6] tSymOk1.res.st.regs = true := rfl
theorem tPresOk2    : regFilePreserved [.x5, .x6, .x8, .x9, .x21] tSymOk2.res.st.regs = true := rfl
theorem tPresJDone  : regFilePreserved [] tSymJDone.res.st.regs = true := rfl
theorem tPresPost   : regFilePreserved [.x3, .x4, .x5] tSymPost.res.st.regs = true := rfl

theorem tMemNilLi     : tSymLi.res.st.mem     = [] := rfl
theorem tMemNilPre1   : tSymPre1.res.st.mem   = [] := rfl
theorem tMemNilSibPre : tSymSibPre.res.st.mem = [] := rfl
theorem tMemNilSibJ   : tSymSibJ.res.st.mem   = [] := rfl
theorem tMemNilL3Sib  : tSymL3Sib.res.st.mem  = [] := rfl
theorem tMemNilMv     : tSymMv.res.st.mem     = [] := rfl
theorem tMemNilBr1    : tSymBr1.res.st.mem    = [] := rfl
theorem tMemNilBr2    : tSymBr2.res.st.mem    = [] := rfl
theorem tMemNilNx     : tSymNx.res.st.mem     = [] := rfl
theorem tMemNilJ      : tSymJ.res.st.mem      = [] := rfl
theorem tMemNilOk0    : tSymOk0.res.st.mem    = [] := rfl
theorem tMemNilOk2    : tSymOk2.res.st.mem    = [] := rfl
theorem tMemNilJDone  : tSymJDone.res.st.mem  = [] := rfl
theorem tMemNilPost   : tSymPost.res.st.mem   = [] := rfl

theorem tcLi     : CodeAt signImage 0x13dc#64 (hb 247 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre1   : CodeAt signImage 0x13e0#64 (hb 248 16) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcSibPre : CodeAt signImage 0x1420#64 (hb 264 2)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcChbol  : CodeAt signImage 0x1428#64 (hb 266 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcSibJ   : CodeAt signImage 0x142c#64 (hb 267 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcL3Sib  : CodeAt signImage 0x1430#64 (hb 268 6)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre2   : CodeAt signImage 0x1448#64 (hb 274 33) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcW      : CodeAt signImage 0x14cc#64 (hb 307 9)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcEcall  : CodeAt signImage 0x14f0#64 (hb 316 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcMv     : CodeAt signImage 0x14f4#64 (hb 317 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcChc    : CodeAt signImage 0x14f8#64 (hb 318 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr1    : CodeAt signImage 0x14fc#64 (hb 319 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr2    : CodeAt signImage 0x1500#64 (hb 320 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcNx     : CodeAt signImage 0x1504#64 (hb 321 2)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJ      : CodeAt signImage 0x150c#64 (hb 323 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk0    : CodeAt signImage 0x1510#64 (hb 324 2)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcUnr    : CodeAt signImage 0x1518#64 (hb 326 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk1    : CodeAt signImage 0x151c#64 (hb 327 8)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk2    : CodeAt signImage 0x153c#64 (hb 335 9)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCbt    : CodeAt signImage 0x1560#64 (hb 344 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJDone  : CodeAt signImage 0x1564#64 (hb 345 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcL3     : CodeAt signImage 0x1568#64 (hb 346 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPost   : CodeAt signImage 0x156c#64 (hb 347 4)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_htLoop     : AutoLayout.SG_PC_sign_ht_loop    = 0x13e0#64 := rfl
theorem pc_hwLoop     : AutoLayout.SG_PC_sign_hwots_loop = 0x14cc#64 := rfl
theorem pc_hwOk       : AutoLayout.SG_PC_sign_hwots_ok   = 0x1510#64 := rfl
theorem pc_memoReject : AutoLayout.SG_PC_memo_reject     = 0x2cc4#64 := rfl

/-! ### 2. Helpers -/

theorem sh1 : (1#64 : Word).toNat % 64 = 1 := rfl
theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh7 : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh8 : (8#64 : Word).toNat % 64 = 8 := rfl
theorem sh12 : (12#64 : Word).toNat % 64 = 12 := rfl
theorem sh24 : (24#64 : Word).toNat % 64 = 24 := rfl
theorem sh48 : (48#64 : Word).toNat % 64 = 48 := rfl

theorem htp_addr (l k : Nat) (_hl : l < 4) (_hk : k < 128) :
    (BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k) =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show ADDR_HT_PARAMS.toNat = 11264 from rfl]
  omega

theorem htp_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)).toNat = 11264 + 128 * l + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem htp_valid (l k : Nat) (hl : l < 4) (hk : k < 128) (hk8 : k % 8 = 0) :
    accessValid ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)) 8 = true :=
  accessValid_of_nat _ 8 (by rw [htp_toNat l k hl hk]; unfold MEMORY_BYTES; omega)
    (by rw [htp_toNat l k hl hk]; omega)

/-- The `HT_PARAMS[l]` cells read by `_start`, in the symbolic executor's address form. -/
theorem htp_mem (s : MachineState) (l : Nat) (hl : l < 4) (ht : HtParamsTableAt s) :
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11264#64) = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11272#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11280#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11328#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11336#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11368#64) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11376#64) = BitVec.ofNat 64 (htCarryT l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11384#64) = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
  have h := ht l hl
  simp only at h
  obtain ⟨h0, h1, h2, _, _, _, _, _, h8, h9, _, _, _, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (11264#64 : Word) = BitVec.ofNat 64 (11264 + 0) from rfl, htp_addr l 0 hl (by omega),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0
  · rw [show (11272#64 : Word) = BitVec.ofNat 64 (11264 + 8) from rfl, htp_addr l 8 hl (by omega)]; exact h1
  · rw [show (11280#64 : Word) = BitVec.ofNat 64 (11264 + 16) from rfl, htp_addr l 16 hl (by omega)]; exact h2
  · rw [show (11328#64 : Word) = BitVec.ofNat 64 (11264 + 64) from rfl, htp_addr l 64 hl (by omega)]; exact h8
  · rw [show (11336#64 : Word) = BitVec.ofNat 64 (11264 + 72) from rfl, htp_addr l 72 hl (by omega)]; exact h9
  · rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, htp_addr l 104 hl (by omega)]; exact h13
  · rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, htp_addr l 112 hl (by omega)]; exact h14
  · rw [show (11384#64 : Word) = BitVec.ofNat 64 (11264 + 120) from rfl, htp_addr l 120 hl (by omega)]; exact h15

private theorem rv64_remu_ofNat' (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : BitVec.ofNat 64 d ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at this; simp at this; omega
  rw [if_neg (by simp [hne])]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
    bv_ofNat_toNat_of_lt (lt_of_lt_of_le (Nat.mod_lt n hd0) (Nat.le_of_lt hd))]

theorem carriedCarry_regs (l : Nat) {a0 : Node} (ha0 : InMerkle a0) :
    rv64_remu (nodeLo1 a0 >>> (htCarryRawBits l - 64)) (BitVec.ofNat 64 (htCarryT l)) =
      BitVec.ofNat 64 (auth0Carry l a0) := by
  have hlt128 : a0.toNat < 2 ^ 128 := lt_trans ha0 (by unfold MERKLE_RADIX; norm_num)
  have hsh : (nodeLo1 a0 >>> (htCarryRawBits l - 64)).toNat = a0.toNat / 2 ^ htCarryRawBits l := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nodeLo1_toNat,
      Nat.mod_eq_of_lt (by omega : a0.toNat / 2 ^ 64 < 2 ^ 64), Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryRawBits]
  have hTlt : htCarryT l < 2 ^ 64 := by
    match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryT]
  have hTpos : 0 < htCarryT l := htCarryT_pos l
  have hq : a0.toNat / 2 ^ htCarryRawBits l < 2 ^ 64 := by
    rw [← hsh]; exact (nodeLo1 a0 >>> (htCarryRawBits l - 64)).isLt
  have heq : nodeLo1 a0 >>> (htCarryRawBits l - 64) = BitVec.ofNat 64 (a0.toNat / 2 ^ htCarryRawBits l) := by
    apply BitVec.eq_of_toNat_eq; rw [hsh, bv_ofNat_toNat_of_lt hq]
  rw [heq, rv64_remu_ofNat' _ _ hq hTpos hTlt]; rfl

theorem bv_mask_mod (a h : Nat) (ha : a < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 a &&& ((1#64 <<< ((BitVec.ofNat 64 h).toNat % 64)) + 0xffffffffffffffff#64) =
      BitVec.ofNat 64 (a % 2 ^ h) := by
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  have h2 : 2 ^ h < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hh
  have hm : (1#64 <<< ((BitVec.ofNat 64 h).toNat % 64)) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ h - 1) := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_shl, Nat.one_mul,
      show (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_ofNat_add_neg_nat h1 h2]
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) ha), Nat.and_two_pow_sub_one_eq_mod]

theorem bv_shr_eq (a h : Nat) (ha : a < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 a >>> ((BitVec.ofNat 64 h).toNat % 64) = BitVec.ofNat 64 (a / 2 ^ h) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh, bv_ofNat_shr ha]

theorem bv_xor_one_ofNat (a : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : a ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow ha (by decide : 1 < 2 ^ 64)
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hlt]; rfl

theorem nodeHiBit_lt2 (nd : Node) : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide

/-- `s1` (`w0` without the counter) as `sign_ht_loop` computes it. -/
def hwBase (l leaf : Nat) (cur : Node × Node) : Word :=
  (((((BitVec.ofNat 64 (nodeHiBit cur.1) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 1)) <<< 48) ||| 4#64) |||
    (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12))

theorem or5_perm (X Y Z W V : Word) :
    ((((X ||| Y) ||| Z) ||| W) ||| V) = ((((Y ||| Z) ||| W) ||| V) ||| X) := by ac_rfl

theorem hw_w0 (l leaf ctr : Nat) (cur : Node × Node) (hl : l < 16) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) :
    hwBase l leaf cur ||| (BitVec.ofNat 64 ctr <<< 24) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit cur.1 * 2 ^ 48 + nodeHiBit cur.2 * 2 ^ 49) := by
  have hn1 := nodeHiBit_lt2 cur.1
  have hn2 := nodeHiBit_lt2 cur.2
  unfold hwBase
  rw [or5_perm, bv_or_shift_eq_add (k := 1) hn1 (by decide) (by omega),
    show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_shift_eq_add (k := 8) (by decide) (by decide) (by omega),
    bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 24) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 48) (by omega) (by decide) (by omega)]
  congr 1
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]
  unfold TAG_H_WOTS; ring

theorem ctrs_addr (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

theorem searchLoop_succ' {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (fuel ctr : Nat) :
    searchLoop inputs decode (fuel + 1) ctr =
      (hQuery (inputs ctr) >>= fun ans =>
        match decode ans with
        | some v => pure (some (ctr, v))
        | none => searchLoop inputs decode fuel (ctr + 1)) := rfl


theorem length_htAuthStrip' (l : Nat) (xs : List Node) : (htAuthStrip l xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    unfold htAuthStrip; dsimp only
    split_ifs
    · cases h : rest.drop 7 with
      | nil =>
        have hle : rest.length ≤ 7 := by
          have := congrArg List.length h; simp at this; omega
        simp [List.length_take, hle]
      | cons a8 tail =>
        have hlen := congrArg List.length h; simp at hlen
        simp [List.length_take]; omega
    · rfl

theorem getD_htAuthStrip' (l : Nat) (xs : List Node) (j : Nat) (hpos : 0 < xs.length) :
    (htAuthStrip l xs).getD j 0 =
      if j = 0 then auth0Strip l (xs.getD 0 0)
      else if l = 3 ∧ j = 8 ∧ 8 < xs.length then auth38Strip (xs.getD 8 0)
      else xs.getD j 0 := by
  cases xs with
  | nil => simp at hpos
  | cons a rest =>
    unfold htAuthStrip; dsimp only
    cases j with
    | zero =>
      simp only [↓reduceIte]
      by_cases hl3 : l = 3
      · subst hl3; simp
      · simp [hl3]
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hl3 : l = 3
      · rw [if_pos hl3]
        simp only [hl3, true_and, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hj7 : j' < 7
        · have hne : j' + 1 ≠ 8 := by omega
          rw [if_neg (by intro h; exact hne h.1)]
          by_cases hr7 : 7 ≤ rest.length
          · rw [List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take_of_lt hj7]
          · have hdrop : rest.drop 7 = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdrop, List.append_nil, List.take_of_length_le (by omega)]
        · by_cases hj8 : j' = 7
          · subst hj8
            cases hd : rest.drop 7 with
            | nil =>
              have hle : rest.length ≤ 7 := by have := congrArg List.length hd; simp at this; omega
              rw [if_neg (by simp; omega)]
              simp [List.take_of_length_le hle]
            | cons a8 tail =>
              have hlen : 7 < rest.length := by have := congrArg List.length hd; simp at this; omega
              rw [if_pos (by simp; omega)]
              rw [List.getElem?_append_right (by simp [List.length_take])]
              have htk : (rest.take 7).length = 7 := by simp [List.length_take, Nat.le_of_lt hlen]
              rw [htk, Nat.sub_self, List.getElem?_cons_zero]
              have ha8 : rest[7]? = some a8 := by
                have := congrArg (fun l => l[0]?) hd
                simpa [List.getElem?_drop] using this
              rw [ha8]; rfl
          · have hne : j' + 1 ≠ 8 := by omega
            rw [if_neg (by intro h; exact hne h.1)]
            cases hd : rest.drop 7 with
            | nil =>
              have hle : rest.length ≤ 7 := by have := congrArg List.length hd; simp at this; omega
              rw [List.append_nil, List.take_of_length_le hle]
            | cons a8 tail =>
              have hlen : 7 < rest.length := by have := congrArg List.length hd; simp at this; omega
              have htk : (rest.take 7).length = 7 := by simp [List.length_take]; omega
              rw [List.getElem?_append_right (by omega), htk,
                show j' - 7 = (j' - 8) + 1 by omega, List.getElem?_cons_succ]
              have htail : tail[j' - 8]? = rest[j']? := by
                have := congrArg (fun l => l[j' - 7]?) hd
                rw [List.getElem?_drop, show 7 + (j' - 7) = j' by omega,
                  show j' - 7 = (j' - 8) + 1 by omega, List.getElem?_cons_succ] at this
                exact this.symm
              rw [htail]
      · rw [if_neg hl3, if_neg (by intro h; exact hl3 h.1)]; rfl

theorem narrCarryLayer_htAuth0 (l : Nat) (hl : l < 4) :
    SignSigCodec.narrCarryLayer (141 + htAuthBase l) = some l := by
  interval_cases l <;> decide

theorem narrCarryLayer_htAuth_pos (l h : Nat) (hl : l < 4) (h0 : 0 < h) (hh : h < htHeight l) :
    SignSigCodec.narrCarryLayer (141 + htAuthBase l + h) = none := by
  interval_cases l <;>
    (simp only [htAuthBase, htHeight] at h0 hh ⊢;
     unfold SignSigCodec.narrCarryLayer; rw [if_neg (by omega)];
     unfold merkleCarryLayer; split <;> first | rfl | omega)

theorem narrAtSign_htAuth {t : MachineState} {l : Nat} {auth : List Node} (hl : l < 4)
    (hlen : auth.length = htHeight l)
    (hauth : ∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (auth.getD h 0) ∧ InMerkle (auth.getD h 0)) :
    ∀ h < htHeight l, SignSigCodec.NarrAtSign t (141 + htAuthBase l + h) ((htAuthStrip l auth).getD h 0) := by
  intro h hh
  have hpos : 0 < auth.length := by interval_cases l <;> (simp [htHeight] at hlen ⊢; omega)
  rw [getD_htAuthStrip' l auth h hpos]
  unfold SignSigCodec.NarrAtSign
  by_cases hz : h = 0
  · subst hz
    simp only [Nat.add_zero, ↓reduceIte, narrCarryLayer_htAuth0 l hl]
    exact ⟨auth.getD 0 0, (hauth 0 hh).2, rfl, (hauth 0 hh).1⟩
  · simp only [hz, ↓reduceIte, narrCarryLayer_htAuth_pos l h hl (by omega) hh]
    by_cases h180 : 141 + htAuthBase l + h = 180
    · have hl3 : l = 3 ∧ h = 8 := by
        interval_cases l <;> (simp [htAuthBase, htHeight] at h180 hh ⊢; omega)
      have hlen8 : 8 < auth.length := by rw [hlen, hl3.1]; decide
      rw [if_pos h180, if_pos ⟨hl3.1, hl3.2, hlen8⟩]
      exact ⟨auth.getD 8 0, hl3.2 ▸ (hauth h hh).2, rfl, hl3.2 ▸ (hauth h hh).1⟩
    · have hnot : ¬ (l = 3 ∧ h = 8 ∧ 8 < auth.length) := by
        rintro ⟨rfl, rfl, _⟩; exact h180 (by decide)
      rw [if_neg h180, if_neg hnot]
      exact (hauth h hh).1

/-! ### 2b. L3 cache accessors (`leafAt` and `InMerkle` for `authPath`) -/

theorem subtreeCacheAt_leafAt {s : MachineState} :
    ∀ {k baseIdx idx : Nat} {tr : MerkleTree},
      SubtreeCacheAt s k baseIdx tr → idx / 2 ^ k = baseIdx →
      SignBuildTree.L3CacheSlot s 0 idx (merkleNodeOf (tr.leafAt k idx))
  | 0, baseIdx, idx, tr, hc, hin => by
      have : idx = baseIdx := by simpa using hin
      subst this; cases tr <;> exact hc
  | k + 1, baseIdx, idx, .leaf _, hc, _ => hc.elim
  | k + 1, baseIdx, idx, .node _ l r, ⟨_, hl, hr⟩, hin => by
      have hdiv : idx / 2 ^ k = 2 * baseIdx + (idx / 2 ^ k) % 2 := by
        have h1 : (idx / 2 ^ k) / 2 = baseIdx := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hin
        omega
      unfold MerkleTree.leafAt
      split_ifs with hpar
      · exact subtreeCacheAt_leafAt hl (by omega)
      · exact subtreeCacheAt_leafAt hr (by omega)

theorem l3CacheAt_leafAt {s : MachineState} {tr : MerkleTree} (hc : L3CacheAt s tr)
    {idx : Nat} (hidx : idx < 512) :
    SignBuildTree.L3CacheSlot s 0 idx (merkleNodeOf (tr.leafAt 9 idx)) :=
  subtreeCacheAt_leafAt hc (Nat.div_eq_of_lt hidx)

theorem authPath_inMerkle : ∀ (k tl h : Nat) (tr : MerkleTree),
    (∀ s baseIdx, SubtreeCacheAt s k baseIdx tr → h < k → InMerkle ((tr.authPath k tl).getD h 0))
  | 0, _, _, _, _, _, _, hh => by omega
  | k + 1, tl, _, .leaf _, _, _, hc, _ => hc.elim
  | k + 1, tl, h, .node _ l r, s, baseIdx, ⟨_, hl, hr⟩, hh => by
      unfold MerkleTree.authPath
      split_ifs
      · have hlen := BuildL3Cache.authPath_length k tl l s (2 * baseIdx) hl
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : h < k
        · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact authPath_inMerkle k tl h l s (2 * baseIdx) hl hlt
        · have heq : h = k := by omega
          subst heq; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          simp [inMerkle_merkleNodeOf]
      · have hlen := BuildL3Cache.authPath_length k tl r s (2 * baseIdx + 1) hr
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : h < k
        · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact authPath_inMerkle k tl h r s (2 * baseIdx + 1) hr hlt
        · have heq : h = k := by omega
          subst heq; rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          simp [inMerkle_merkleNodeOf]

/-! ### 3. The ideal layer body -/

/-- One HT layer of `signHtLoopE` (sibling leaf carry, counter search, then the layer tree), without recursion. -/
def htLayerM (skSeed : BitVec 128) (l3Cache : MerkleTree) (l remPos : Nat) (cur : Node × Node) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let leaf := remPos % 2 ^ htHeight l
  let tree := remPos / 2 ^ htHeight l
  let sibNd ← sibNodeM skSeed l3Cache l tree (leaf ^^^ 1)
  let targetCarry := auth0Carry l sibNd
  let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2)
    (decodeHWotsTarget l targetCarry) (htMaxCtr l) 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← htLayerSignM skSeed l3Cache l tree leaf (htVf vHt)
      pure (some (ctrL, vHt, r))

theorem signHtLoopE_succ (skSeed : BitVec 128) (l3Cache : MerkleTree) (rem remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) :
    signHtLoopE skSeed l3Cache (rem + 1) remPos cur s1s oths auths ctrs =
      (htLayerM skSeed l3Cache (D_LAYERS - (rem + 1)) remPos cur >>= fun o =>
        match o with
        | none => pure (Sum.inl (D_LAYERS - (rem + 1)))
        | some (ctrL, vHt, r) =>
            signHtLoopE skSeed l3Cache rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) r.1
              (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
              (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) r.2.2)
              (auths ++ htAuthStrip (D_LAYERS - (rem + 1)) r.2.1) (ctrL :: ctrs)) := by
  simp only [signHtLoopE, htLayerM, bind_assoc]
  congr 1; funext sibNd
  congr 1; funext found
  rcases found with _ | ⟨ctrL, vHt⟩
  · simp only [pure_bind]
  · simp only [bind_assoc, pure_bind]

/-! ### 4. One `H_wots` trial (`sign_hwots_loop` → `check_hwots_carry` → `beqz a0` + `beq a2, s6`) -/

def hwClobT : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwMem : List (Nat × Nat) := [(0x1000, 0x1008), (0x1200, 0x1220)]

/-- `HBUF w1..w7` of the merged `H_wots` query. -/
def HbufTail (s : MachineState) (tree : Nat) (cur : Node × Node) : Prop :=
  s.getMem 4104#64 = BitVec.ofNat 64 tree ∧ s.getMem 4112#64 = nodeLo0 cur.1 ∧
  s.getMem 4120#64 = nodeLo1 cur.1 ∧ s.getMem 4128#64 = nodeLo0 cur.2 ∧
  s.getMem 4136#64 = nodeLo1 cur.2 ∧ s.getMem 4144#64 = 0#64 ∧ s.getMem 4152#64 = 0#64

theorem HbufTail.of_memEq {s t : MachineState} {tree : Nat} {cur : Node × Node} (h : HbufTail s tree cur)
    (hm : MemEqOutside hwMem s t) : HbufTail t tree cur := by
  have k : ∀ a : Word, 4104 ≤ a.toNat → a.toNat < 4160 → t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a (by intro r hr; simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
             rcases hr with rfl | rfl <;> (dsimp only; omega))
  exact ⟨(k _ (by decide) (by decide)).trans h.1, (k _ (by decide) (by decide)).trans h.2.1,
    (k _ (by decide) (by decide)).trans h.2.2.1, (k _ (by decide) (by decide)).trans h.2.2.2.1,
    (k _ (by decide) (by decide)).trans h.2.2.2.2.1, (k _ (by decide) (by decide)).trans h.2.2.2.2.2.1,
    (k _ (by decide) (by decide)).trans h.2.2.2.2.2.2⟩

theorem staticFree_hwMem : ∀ r ∈ hwMem, StaticFree r := by
  intro r hr; simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [StaticFree, SIGN_SEL_LO]

theorem hwTrial (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree)
    (l tree leaf ctr targetCarry : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) (htc : targetCarry < htCarryT l) (s : MachineState)
    (hpc : s.pc = 0x14cc#64) (hstat : SignStatic sk msg l3Cache s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx9 : s.getReg .x9 = hwBase l leaf cur)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 targetCarry) (htail : HbufTail s tree cur) :
    SimRun signImage s (hQuery (wireHWots l tree leaf ctr cur.1 cur.2)) (14 + CHC_MAX_STEPS)
      (fun t ans c =>
        c.steps ≤ 14 + CHC_MAX_STEPS ∧ c.cycles ≤ 14 + CHC_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES ∧
        RegsPreserved hwClobT s t ∧ MemEqOutside hwMem s t ∧
        (∀ v, decodeHWotsTarget l targetCarry ans = some v → t.pc = 0x1510#64 ∧
          wotsValidX l v ∧
          t.getReg .x11 = BitVec.ofNat 64 (rankWots l v % 2 ^ 64) ∧
          t.getReg .x13 = BitVec.ofNat 64 (rankWots l v / 2 ^ 64)) ∧
        (decodeHWotsTarget l targetCarry ans = none → t.pc = 0x1504#64)) := by
  have hTlt : htCarryT l < 2 ^ 64 := by interval_cases l <;> decide
  have hst1 := symRun_reloc tSymW tIndepW tcW s hpc trivial
  set s1 := tSymW.res.st.toState s (tSymW.res.pc.eval s + (0x14cc#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x14f0#64 := by simp only [s1, SymState.toState_pc, tSymW.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved tPresW s _
  have hmt : ∀ a : Word, a ≠ 4096#64 → s1.getMem a = s.getMem a := fun a ha => by
    simp [s1, tSymW.res, memEval, Addr.eval, ha]
  have hmem1 : MemEqOutside [(0x1000, 0x1008)] s s1 := by
    intro a ha
    have h0 := ha (0x1000, 0x1008) (by simp)
    exact hmt a (by intro heq; rw [heq] at h0; simp at h0)
  have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, tSymW.res, RegFile.get, E.eval]
  have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, tSymW.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x11 : s1.getReg .x11 = 64#64 := by simp [s1, tSymW.res, RegFile.get, E.eval]
  have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, tSymW.res, RegFile.get, E.eval, ADDR_HOUT]
  have hw0 : s1.getMem 4096#64 = s.getReg .x9 ||| (s.getReg .x8 <<< 24) := by
    simp [s1, tSymW.res, memEval, Addr.eval, E.eval, BinOp.eval, sh24]
  have hfE : fetch signImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at tcEcall 0 _ rfl s1 (by rw [hpc1]; decide), decode_ecall]
  have hvalid : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s1 = wireHWots l tree leaf ctr cur.1 cur.2 := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
    unfold wireHWots
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 4096#64 by decide, hw0, hx9, hx8,
        hw_w0 l leaf ctr cur (by omega) hlf hc]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 4104#64 by decide, hmt _ (by decide), htail.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 4112#64 by decide, hmt _ (by decide), htail.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 4120#64 by decide, hmt _ (by decide), htail.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 4128#64 by decide, hmt _ (by decide), htail.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 4136#64 by decide, hmt _ (by decide), htail.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 4144#64 by decide, hmt _ (by decide), htail.2.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 4152#64 by decide, hmt _ (by decide), htail.2.2.2.2.2.2]; rfl
  have hPreHash := SimRun.steps_then hst1 (SimRun.of_hash hfE hs1_x5 hvalid hquery)
  refine (SignHMsg.SimRun.then_steps_var (M := 4 + CHC_MAX_STEPS) hPreHash ?_).conseq
    (by simp only [tSymW.res]; omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  set s2 := writeHash s1 ans
  have hpc2 : s2.pc = 0x14f4#64 := by rw [writeHash_pc, hpc1]; decide
  have hw := writeHash_getMem_words s1 ans
  rw [hs1_x12] at hw
  -- `mv a0, gp`
  have hst3 := symRun_reloc tSymMv tIndepMv tcMv s2 hpc2 trivial
  set s3 := tSymMv.res.st.toState s2 (tSymMv.res.pc.eval s2 + (0x14f4#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x14f8#64 := by simp only [s3, SymState.toState_pc, tSymMv.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved tPresMv s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tMemNilMv s2 _
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 l := by
    simp only [s3, SymState.toState_getReg, tSymMv.res, RegFile.get, E.eval]
    rw [show s2.getReg .x3 = s1.getReg .x3 from writeHash_getReg .., hregs1 .x3 (by decide), hx3]
  -- `call check_hwots_carry`
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x14fc#64).setPC AutoLayout.SG_PC_check_hwots_carry) :=
    Steps.of_jal_ra_code tcChc 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x14fc#64).setPC AutoLayout.SG_PC_check_hwots_carry
  have hs4m : ∀ a, s4.getMem a = s2.getMem a := fun a => by
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  have hm24 : MemEqOutside hwMem s s4 := by
    intro a ha
    have h1 := ha (0x1000, 0x1008) (by simp [hwMem])
    have h2 := ha (0x1200, 0x1220) (by simp [hwMem])
    rw [hs4m, writeHash_getMem_ne s1 ans a (by rw [hs1_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2)
      (by rw [hs1_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2)
      (by rw [hs1_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2)
      (by rw [hs1_x12]; intro e; rw [e] at h2; simp [ADDR_HOUT] at h2),
      hmem1 a (by intro r hr; simp at hr; subst hr; exact h1)]
  have hs4_x2 : s4.getReg .x2 = s.getReg .x2 := by
    rw [hs4r .x2 (by decide), hregs3 .x2 (by decide)]
    simp only [s2, writeHash_getReg]; exact hregs1 .x2 (by decide)
  have hstat4 : SignStatic sk msg l3Cache s4 := hstat.of_memEqOutside hs4_x2 hm24 staticFree_hwMem
  obtain ⟨n5, c5, t5, hn5, hc5, hst5, hpc5, ht5_10, ht5_ok, hregs5, hmem5⟩ :=
    checkHwotsCarry_spec AutoLayout.codeAt_SG_check_hwots_carry l hl ans s4 rfl
      ((hs4r .x10 (by decide)).trans hs3_x10) hstat4.ht
      ((hs4m _).trans hw.1) ((hs4m _).trans hw.2.1) ((hs4m _).trans hw.2.2.1)
  have hpc5' : t5.pc = 0x14fc#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs2 : RegsPreserved [] s1 s2 := fun r _ => writeHash_getReg s1 ans r
  have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s3 :=
    (hregs1.trans hregs2 (fun _ h => h) (by simp)).trans hregs3 (fun _ h => h) (by decide)
  have r2 : RegsPreserved [.x1] s3 s4 :=
    (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have r12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s4 := r1.trans r2 (by decide) (by decide)
  have r5 : RegsPreserved hwClobT s t5 := r12.trans hregs5 (by decide) (by decide)
  have hm5 : MemEqOutside hwMem s t5 := fun a ha => (hmem5 a).trans (hm24 a ha)
  -- `beqz a0, sign_hwots_next`
  have hst6 := symRun_reloc tSymBr1 tIndepBr1 tcBr1 t5 hpc5' trivial
  set t6 := tSymBr1.res.st.toState t5 (tSymBr1.res.pc.eval t5 + (0x14fc#64 - 0x1000#64))
  have hregs6 : RegsPreserved [] t5 t6 := SymState.regsPreserved tPresBr1 t5 _
  have hmem6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil tMemNilBr1 t5 _
  cases hcar : decodeHWotsCarry l ans with
  | none =>
    have hnok : ¬ hwotsCarryOk l ans := fun h => by
      have h1 := (decodeHWotsCarry_isSome_iff_ok l ans).mpr h
      rw [hcar] at h1; simp at h1
    have h10 : t5.getReg .x10 = 0#64 := by rw [ht5_10, if_neg hnok]
    have hn5' : n5 ≤ CHC_MAX_STEPS := by rw [if_neg hnok] at hn5; unfold CHC_MAX_STEPS; omega
    have hc5' : c5 ≤ CHC_MAX_CYCLES := by rw [if_neg hnok] at hc5; unfold CHC_MAX_CYCLES; omega
    have hpc6 : t6.pc = 0x1504#64 := by
      simp only [t6, SymState.toState_pc, tSymBr1.res, E.eval, CmpOp.eval, h10]; decide
    refine ⟨1 + 1 + n5 + 1, 1 + 1 + c5 + 1, t6, by omega,
      Steps.of_eq (hst3.trans (hj4.trans (hst5.trans hst6)))
        (by rw [show tSymMv.res.steps = 1 from rfl, show tSymBr1.res.steps = 1 from rfl]; omega)
        (by rw [show tSymMv.res.cycles = 1 from rfl, show tSymBr1.res.cycles = 1 from rfl]; omega),
      ?_, ?_, r5.trans hregs6 (fun _ h => h) (by simp), fun a ha => (hmem6 a).trans (hm5 a ha), ?_, fun _ => hpc6⟩
    · simp only [ExecCost.add, tSymW.res]; omega
    · simp only [ExecCost.add, tSymW.res, blocks_wireHWots]; omega
    · intro v hv; unfold decodeHWotsTarget at hv; rw [hcar] at hv; cases hv
  | some vc =>
    obtain ⟨v0, c0⟩ := vc
    have hok : hwotsCarryOk l ans := (decodeHWotsCarry_isSome_iff_ok l ans).mp (by rw [hcar]; rfl)
    obtain ⟨hval0, hc0lt, _, hrank0, hcar0⟩ := (decodeHWotsCarry_some_iff l ans v0 c0).mp hcar
    have h10 : t5.getReg .x10 = 1#64 := by rw [ht5_10, if_pos hok]
    obtain ⟨h11, h12, h13⟩ := ht5_ok hok
    rw [hrank0] at h11 h13
    rw [hcar0] at h12
    have hn5' : n5 ≤ CHC_MAX_STEPS := by rw [if_pos hok] at hn5; exact hn5
    have hc5' : c5 ≤ CHC_MAX_CYCLES := by rw [if_pos hok] at hc5; exact hc5
    have hpc6 : t6.pc = 0x1500#64 := by
      simp only [t6, SymState.toState_pc, tSymBr1.res, E.eval, CmpOp.eval, h10]; decide
    -- `beq a2, s6, sign_hwots_ok`
    have hst7 := symRun_reloc tSymBr2 tIndepBr2 tcBr2 t6 hpc6 trivial
    set t7 := tSymBr2.res.st.toState t6 (tSymBr2.res.pc.eval t6 + (0x1500#64 - 0x1000#64))
    have hregs7 : RegsPreserved [] t6 t7 := SymState.regsPreserved tPresBr2 t6 _
    have hmem7 : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil tMemNilBr2 t6 _
    have ht6_12 : t6.getReg .x12 = BitVec.ofNat 64 c0 := (hregs6 .x12 (by simp)).trans h12
    have ht6_22 : t6.getReg .x22 = BitVec.ofNat 64 targetCarry :=
      (hregs6 .x22 (by simp)).trans ((r5 .x22 (by decide)).trans hx22)
    have hbeq : (BitVec.ofNat 64 c0 == BitVec.ofNat 64 targetCarry) = decide (c0 = targetCarry) := by
      apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro h; have := congrArg BitVec.toNat h
        rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
      · intro h; subst h; rfl
    refine ⟨1 + 1 + n5 + 1 + 1, 1 + 1 + c5 + 1 + 1, t7, by omega,
      Steps.of_eq (hst3.trans (hj4.trans (hst5.trans (hst6.trans hst7))))
        (by rw [show tSymMv.res.steps = 1 from rfl, show tSymBr1.res.steps = 1 from rfl,
                show tSymBr2.res.steps = 1 from rfl]; omega)
        (by rw [show tSymMv.res.cycles = 1 from rfl, show tSymBr1.res.cycles = 1 from rfl,
                show tSymBr2.res.cycles = 1 from rfl]; omega),
      ?_, ?_, (r5.trans hregs6 (fun _ h => h) (by simp)).trans hregs7 (fun _ h => h) (by simp),
      fun a ha => (hmem7 a).trans ((hmem6 a).trans (hm5 a ha)), ?_, ?_⟩
    · simp only [ExecCost.add, tSymW.res]; omega
    · simp only [ExecCost.add, tSymW.res, blocks_wireHWots]; omega
    · intro v hv
      unfold decodeHWotsTarget at hv; rw [hcar] at hv; dsimp only at hv
      split_ifs at hv with heq
      · cases hv
        refine ⟨?_, hval0,
          by rw [hregs7 .x11 (by simp), hregs6 .x11 (by simp), h11],
          by rw [hregs7 .x13 (by simp), hregs6 .x13 (by simp), h13]⟩
        simp only [t7, SymState.toState_pc, tSymBr2.res, E.eval, CmpOp.eval, ht6_12, ht6_22, heq,
          beq_self_eq_true, ↓reduceIte]; decide
    · intro hv
      unfold decodeHWotsTarget at hv; rw [hcar] at hv; dsimp only at hv
      have hne : c0 ≠ targetCarry := by intro heq; rw [if_pos heq] at hv; cases hv
      simp only [t7, SymState.toState_pc, tSymBr2.res, E.eval, CmpOp.eval, ht6_12, ht6_22, hbeq, hne,
        decide_false, Bool.false_eq_true, ↓reduceIte]; decide

/-! ### 5. The counter search `sign_hwots_loop` against `searchLoop` -/

theorem hwSearch (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree)
    (l tree leaf targetCarry : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (htc : targetCarry < htCarryT l) :
    ∀ (fuel ctr : Nat) (s : MachineState), 1 ≤ fuel → ctr + fuel = htMaxCtr l →
      s.pc = 0x14cc#64 → SignStatic sk msg l3Cache s → s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr → s.getReg .x9 = hwBase l leaf cur →
      s.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) → s.getReg .x22 = BitVec.ofNat 64 targetCarry →
      HbufTail s tree cur →
      SimRun signImage s (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2)
          (decodeHWotsTarget l targetCarry) fuel ctr)
        ((17 + CHC_MAX_STEPS) * fuel)
        (fun t res c =>
          c.steps ≤ (17 + CHC_MAX_STEPS) * fuel ∧
          c.cycles ≤ (17 + CHC_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES) * fuel ∧
          RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
          match res with
          | none => t.pc = AutoLayout.SG_PC_memo_reject
          | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x1510#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              wotsValidX l v ∧
              t.getReg .x11 = BitVec.ofNat 64 (rankWots l v % 2 ^ 64) ∧
              t.getReg .x13 = BitVec.ofNat 64 (rankWots l v / 2 ^ 64)) := by
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hstat hx3 hx8 hx9 hx21 hx22 htail
    have hctr : ctr < htMaxCtr l := by omega
    have hT := hwTrial sk msg l3Cache l tree leaf ctr targetCarry cur hl hlf (by omega) htc s hpc hstat
      hx3 hx8 hx9 hx22 htail
    rw [searchLoop_succ']
    refine (SimRun.bind hT (m₂ := 3 + (17 + CHC_MAX_STEPS) * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 3 + (17 + CHC_MAX_STEPS) * fuel' ∧
        c.cycles ≤ 3 + (17 + CHC_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES) * fuel' ∧
        RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
        match res with
        | none => t.pc = AutoLayout.SG_PC_memo_reject
        | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x1510#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            wotsValidX l v ∧
            t.getReg .x11 = BitVec.ofNat 64 (rankWots l v % 2 ^ 64) ∧
            t.getReg .x13 = BitVec.ofNat 64 (rankWots l v / 2 ^ 64))
      (fun t ans c₁ hP _ => ?_)).conseq (by rw [Nat.mul_succ]; omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hfound, hnone⟩ := hP
      have htx8 : t.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregsT .x8 (by decide), hx8]
      have hregsT' : RegsPreserved hwClob s t := hregsT.mono (by decide)
      cases hdw : decodeHWotsTarget l targetCarry ans with
      | some v =>
        obtain ⟨hpcT, hvalT, hx11T, hx13T⟩ := hfound v hdw
        refine (SimRun.of_steps_val (some (ctr, v)) (Steps.refl t)).conseq (by omega) ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregsT', hmemT, hctr, hpcT, htx8, hvalT, hx11T, hx13T⟩
      | none =>
        have hpcT := hnone hdw
        have hst1 := symRun_reloc tSymNx tIndepNx tcNx t hpcT trivial
        set t1 := tSymNx.res.st.toState t (tSymNx.res.pc.eval t + (0x1504#64 - 0x1000#64))
        have hregs1 : RegsPreserved [.x8] t t1 := SymState.regsPreserved tPresNx t _
        have hmem1 : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil tMemNilNx t _
        have ht21 : t.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by rw [hregsT .x21 (by decide), hx21]
        have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 (htMaxCtr l)) =
            decide (ctr + 1 < htMaxCtr l) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          exact bv_ofNat_slt (by omega) (by omega)
        have ht1x8 : t1.getReg .x8 = BitVec.ofNat 64 (ctr + 1) := by
          simp [t1, tSymNx.res, RegFile.get, E.eval, BinOp.eval, htx8, bv_ofNat_add]
        have hregs_s1 : RegsPreserved hwClob s t1 := hregsT'.trans hregs1 (fun _ h => h) (by decide)
        have hmem_s1 : MemEqOutside hwMem s t1 := fun a ha => (hmem1 a).trans (hmemT a ha)
        cases fuel' with
        | zero =>
          have hge : ¬ (ctr + 1 < htMaxCtr l) := by omega
          have hpc1 : t1.pc = 0x150c#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            decide
          have hstJ := symRun_reloc tSymJ tIndepJ tcJ t1 hpc1 trivial
          set t2 := tSymJ.res.st.toState t1 (tSymJ.res.pc.eval t1 + (0x150c#64 - 0x1000#64))
          have hpc2 : t2.pc = AutoLayout.SG_PC_memo_reject := by
            rw [pc_memoReject]; simp only [t2, SymState.toState_pc, tSymJ.res, E.eval]; decide
          refine (SimRun.of_steps_val none (hst1.trans hstJ)).conseq (by simp [tSymNx.res, tSymJ.res]) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by simp [tSymNx.res, tSymJ.res], by simp [tSymNx.res, tSymJ.res],
            hregs_s1.trans (SymState.regsPreserved tPresJ t1 _) (fun _ h => h) (by simp),
            fun a ha => (SymState.memEq_of_nil tMemNilJ t1 _ a).trans (hmem_s1 a ha), hpc2⟩
        | succ f'' =>
          have hlt : ctr + 1 < htMaxCtr l := by omega
          have hpc1 : t1.pc = 0x14cc#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hlt, decide_true, ↓reduceIte]
            decide
          have hstat1 : SignStatic sk msg l3Cache t1 :=
            hstat.of_memEqOutside (hregs_s1 .x2 (by decide)) hmem_s1 staticFree_hwMem
          have hrec := ih (ctr + 1) t1 (by omega) (by omega) hpc1 hstat1
            (by rw [hregs_s1 .x3 (by decide), hx3]) ht1x8 (by rw [hregs_s1 .x9 (by decide), hx9])
            (by rw [hregs_s1 .x21 (by decide), hx21]) (by rw [hregs_s1 .x22 (by decide), hx22])
            (htail.of_memEq hmem_s1)
          refine (SimRun.steps_then hst1 hrec).conseq (by rw [show tSymNx.res.steps = 2 from rfl]; omega) ?_
          rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
          refine ⟨by simp [ExecCost.add, tSymNx.res]; omega, by simp [ExecCost.add, tSymNx.res]; omega,
            hregs_s1.trans hregs' (fun _ h => h) (fun _ h => h), hmem_s1.trans hmem', hm'⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hs1, hc1, _⟩, _, ⟨hs2, hc2, hregs, hmem, hm⟩, _, rfl⟩ _
      refine ⟨by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega,
        by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega, hregs, hmem, hm⟩

/-! ### 6. Prefix (`sign_ht_loop` + `sh_l3_sib` / `ht_build_one_leaf`) and loop tail -/

/-- Footprint of `htPre`. -/
def preMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (SIGN_SEL_LO - 32, SIGN_SEL_LO)]

def preClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x26, .x27, .x28, .x29, .x30, .x31]

theorem staticFree_preMem : ∀ r ∈ preMem, StaticFree r := by
  intro r hr
  simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp only [StaticFree, SIGN_SEL_LO]; omega)

private theorem l3_sib_addr (leaf : Nat) (hlf : leaf < 512) :
    (((BitVec.ofNat 64 leaf ^^^ 1#64) + 512#64) <<< 5 + 524296#64) =
      ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + (leaf ^^^ 1))) + 8#64 := by
  have hsib : leaf ^^^ 1 < 512 := Nat.xor_lt_two_pow (by omega : leaf < 2 ^ 9) (by decide : 1 < 2 ^ 9)
  rw [bv_xor_one_ofNat leaf (by omega), show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [ADDR_L3_CACHE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem htPre (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree)
    (l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hrp : remPos < 2 ^ 37) (s : MachineState) (hpc : s.pc = 0x13e0#64)
    (hstat : SignStatic sk msg l3Cache s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : SignBuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (sibNodeM (skSeedOf sk) l3Cache l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1))
      55053
      (fun u sibNd c =>
        c.steps ≤ 55053 ∧ c.cycles ≤ 320056 ∧ u.pc = 0x14cc#64 ∧
        RegsPreserved preClob s u ∧ MemEqOutside preMem s u ∧
        u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
        u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
        u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
        u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
        u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
        u.getReg .x22 = BitVec.ofNat 64 (auth0Carry l sibNd) ∧
        u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
        HbufTail u (remPos / 2 ^ htHeight l) cur) := by
  obtain ⟨m0, mL, mW, mM, _, _, _, _⟩ := htp_mem s l hl hstat.ht
  have hh : htHeight l < 64 := by interval_cases l <;> decide
  have h2pow : 2 ^ htHeight l ≤ 1024 := by interval_cases l <;> decide
  have hW : 1 ≤ htW l ∧ htW l < 0x10000000 := by interval_cases l <;> decide
  have hobl1 : tSymPre1.res.obligs s := by
    simp only [Result.obligs, tSymPre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, sh7]
    exact ⟨htp_valid l 64 hl (by omega) (by omega), htp_valid l 16 hl (by omega) (by omega),
      htp_valid l 8 hl (by omega) (by omega), htp_valid l 0 hl (by omega) (by omega)⟩
  have hst1 := symRun_reloc tSymPre1 tIndepPre1 tcPre1 s hpc hobl1
  set s1 := tSymPre1.res.st.toState s (tSymPre1.res.pc.eval s + (0x13e0#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x18, .x19, .x20, .x21, .x26, .x27] s s1 :=
    SymState.regsPreserved tPresPre1 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilPre1 s _
  have hleaf_lt : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  have hsib_lt : (remPos % 2 ^ htHeight l) ^^^ 1 < 4096 :=
    Nat.xor_lt_two_pow (by omega : remPos % 2 ^ htHeight l < 2 ^ 12) (by decide : 1 < 2 ^ 12)
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_shr_eq remPos (htHeight l) (by omega) hh
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, m0]
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_mask_mod remPos (htHeight l) (by omega) hh
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mM]
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 (htL l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mL]
  have hs1_27 : s1.getReg .x27 = BitVec.ofNat 64 (htW l - 1) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mW]
    exact SignBgsOwnerBase.bv_ofNat_sub1_small hW.1 hW.2
  -- Common continuation at `sh_got_sib` (`0x1448`)
  have hCont : ∀ (s3 : MachineState) (sibNd : Node),
      s3.pc = 0x1448#64 → InMerkle sibNd →
      s3.getReg .x15 = nodeLo1 sibNd →
      RegsPreserved preClob s s3 → MemEqOutside preMem s s3 →
      s3.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) →
      s3.getReg .x19 = BitVec.ofNat 64 (htHeight l) →
      s3.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) →
      s3.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) →
      s3.getReg .x26 = BitVec.ofNat 64 (htL l) →
      s3.getReg .x27 = BitVec.ofNat 64 (htW l - 1) →
      ∃ u, Steps signImage s3 33 36 u ∧ u.pc = 0x14cc#64 ∧
        RegsPreserved preClob s u ∧ MemEqOutside preMem s u ∧
        u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
        u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
        u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
        u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
        u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
        u.getReg .x22 = BitVec.ofNat 64 (auth0Carry l sibNd) ∧
        u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
        HbufTail u (remPos / 2 ^ htHeight l) cur := by
    intro s3 sibNd hpc3 hM h15 hregs3 hmem_s3 hs3_18 hs3_19 hs3_20 hs3_21 hs3_26 hs3_27
    have hs3_x2 : s3.getReg .x2 = s.getReg .x2 := hregs3 .x2 (by decide)
    have hstat3 : SignStatic sk msg l3Cache s3 := hstat.of_memEqOutside hs3_x2 hmem_s3 staticFree_preMem
    have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 l := (hregs3 .x3 (by decide)).trans hx3
    have hch3 : SignBuildTree.ChildAt s3 cur.1 cur.2 := by
      have hk : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a80 → s3.getMem a = s.getMem a := fun a h1 h2 =>
        hmem_s3 a (fun r hr => by
          simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp only [SIGN_SEL_LO]; omega))
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hch
      exact ⟨(hk _ (by decide) (by decide)).trans c0, (hk _ (by decide) (by decide)).trans c1,
        (hk _ (by decide) (by decide)).trans c2, (hk _ (by decide) (by decide)).trans c3,
        (hk _ (by decide) (by decide)).trans c4, (hk _ (by decide) (by decide)).trans c5⟩
    obtain ⟨_, _, _, _, _, _, mT, mRL⟩ := htp_mem s3 l hl hstat3.ht
    have hobl2 : tSymPre2.res.obligs s3 := by
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
        (simp only [Result.obligs, tSymPre2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_x3]; decide)
    have hst4 := symRun_reloc tSymPre2 tIndepPre2 tcPre2 s3 hpc3 hobl2
    set u := tSymPre2.res.st.toState s3 (tSymPre2.res.pc.eval s3 + (0x1448#64 - 0x1000#64))
    have hregs4 : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x22, .x28, .x29] s3 u :=
      SymState.regsPreserved tPresPre2 s3 _
    have hmem4 : MemEqOutside [(0x1008, 0x1040)] s3 u := by
      intro a ha
      have h0 := ha (0x1008, 0x1040) (by simp)
      have hne : ∀ k : Nat, 4104 ≤ k → k < 4160 → a ≠ BitVec.ofNat 64 k := fun k h1 h2 heq => by
        rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h0; omega
      simp only [u, SymState.toState_getMem, tSymPre2.res, memEval, Addr.eval,
        hne 4104 (by omega) (by omega), hne 4112 (by omega) (by omega), hne 4120 (by omega) (by omega),
        hne 4128 (by omega) (by omega), hne 4136 (by omega) (by omega), hne 4144 (by omega) (by omega),
        hne 4152 (by omega) (by omega), ↓reduceIte]
    have hrl_sh : (BitVec.ofNat 64 (htCarryRawBits l - 64)).toNat % 64 = htCarryRawBits l - 64 := by
      interval_cases l <;> decide
    refine ⟨u, Steps.of_eq hst4 rfl rfl,
      by simp only [u, SymState.toState_pc, tSymPre2.res, E.eval]; decide,
      hregs3.trans hregs4 (fun _ h => h) (by decide),
      fun a ha => by
        rw [hmem4 a (fun r hr => by
              simp at hr; subst hr
              rcases ha (0x1000, 0x11c0) (by simp [preMem]) with h | h <;> [left; right] <;> omega),
            hmem_s3 a ha],
      by simp [u, tSymPre2.res, RegFile.get, E.eval], ?_,
      (hregs4 .x18 (by decide)).trans hs3_18,
      (hregs4 .x19 (by decide)).trans hs3_19,
      (hregs4 .x20 (by decide)).trans hs3_20,
      (hregs4 .x21 (by decide)).trans hs3_21,
      ?_,
      (hregs4 .x26 (by decide)).trans hs3_26,
      (hregs4 .x27 (by decide)).trans hs3_27, ?_⟩
    · have hc16 : s3.getMem 10832#64 = BitVec.ofNat 64 (nodeHiBit cur.1) := hch3.2.2.1
      have hc48 : s3.getMem 10864#64 = BitVec.ofNat 64 (nodeHiBit cur.2) := hch3.2.2.2.2.2
      simp only [u, SymState.toState_getReg, tSymPre2.res, RegFile.get, E.eval, BinOp.eval, sh1, sh8, sh12, sh48]
      rw [hc16, hc48, hs3_x3, hs3_20]; rfl
    · simp only [u, SymState.toState_getReg, tSymPre2.res, RegFile.get, E.eval, BinOp.eval, hs3_x3, sh7, mT, mRL,
        h15, hrl_sh]
      exact carriedCarry_regs l hM
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [u, SymState.toState_getMem, tSymPre2.res, memEval, Addr.eval, E.eval, ↓reduceIte, hs3_18]
      · rw [← hch3.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · rw [← hch3.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · rw [← hch3.2.2.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · rw [← hch3.2.2.2.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · simp [u, tSymPre2.res, memEval, Addr.eval, E.eval]
      · simp [u, tSymPre2.res, memEval, Addr.eval, E.eval]
  -- Branch on `l < 3` (`htMerged l = true`) vs `l = 3` (`htMerged l = false`)
  unfold sibNodeM
  by_cases hm : l < 3
  · have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    rw [if_pos hmg]
    have hpc1 : s1.pc = 0x1420#64 := by
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
        (simp only [s1, SymState.toState_pc, tSymPre1.res, E.eval, CmpOp.eval, hx3]; decide)
    -- `addi s1, gp, 0; xori s6, s4, 1`
    have hst1b := symRun_reloc tSymSibPre tIndepSibPre tcSibPre s1 hpc1 trivial
    set s1b := tSymSibPre.res.st.toState s1 (tSymSibPre.res.pc.eval s1 + (0x1420#64 - 0x1000#64))
    have hpc1b : s1b.pc = 0x1428#64 := by simp only [s1b, SymState.toState_pc, tSymSibPre.res, E.eval]; decide
    have hregs1b : RegsPreserved [.x9, .x22] s1 s1b := SymState.regsPreserved tPresSibPre s1 _
    have hmem1b : ∀ a, s1b.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilSibPre s1 _
    have hs1b_9 : s1b.getReg .x9 = BitVec.ofNat 64 l := by
      simp only [s1b, SymState.toState_getReg, tSymSibPre.res, RegFile.get, E.eval]
      rw [hregs1 .x3 (by decide), hx3]
    have hs1b_22 : s1b.getReg .x22 = BitVec.ofNat 64 ((remPos % 2 ^ htHeight l) ^^^ 1) := by
      simp only [s1b, SymState.toState_getReg, tSymSibPre.res, RegFile.get, E.eval, BinOp.eval, hs1_20]
      exact bv_xor_one_ofNat _ (by omega)
    -- `call ht_build_one_leaf`
    have hj2 : Steps signImage s1b 1 1 ((s1b.setReg .x1 0x142c#64).setPC AutoLayout.SG_PC_ht_build_one_leaf) :=
      Steps.of_jal_ra_code tcChbol 0 _ _ rfl rfl _ _ rfl (by decide) s1b (by rw [hpc1b]; rfl)
    set s2 := (s1b.setReg .x1 0x142c#64).setPC AutoLayout.SG_PC_ht_build_one_leaf
    have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1b, hmem1]
    have hs2r : ∀ rg, rg ≠ .x1 → s2.getReg rg = s1b.getReg rg := fun rg h => by
      simp only [s2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
    have hsp2 : s2.getReg .x2 = SIGN_SEL_BASE := by
      rw [hs2r .x2 (by decide), hregs1b .x2 (by decide), hregs1 .x2 (by decide), hstat.sp]
    have hbol := htBuildOneLeaf_spec (skSeedOf sk) l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1)
      SIGN_SEL_BASE hl hsib_lt (by decide) (by decide) (by decide) s2 rfl hsp2
      ((hs2r .x9 (by decide)).trans hs1b_9)
      ((hs2r .x18 (by decide)).trans ((hregs1b .x18 (by decide)).trans hs1_18))
      ((hs2r .x22 (by decide)).trans hs1b_22)
      ((hs2r .x26 (by decide)).trans ((hregs1b .x26 (by decide)).trans hs1_26))
      ((hs2r .x27 (by decide)).trans ((hregs1b .x27 (by decide)).trans hs1_27))
      ((hs2m _).trans hstat.seed.1) ((hs2m _).trans hstat.seed.2)
    have hpre := SimRun.steps_then ((hst1.trans hst1b).trans hj2) hbol
    have hbind := SimRun.bind hpre (m₂ := 34)
      (P₂ := fun _ _ _ u sibNd c =>
        c.steps ≤ 34 ∧ c.cycles ≤ 37 ∧ u.pc = 0x14cc#64 ∧
        RegsPreserved preClob s u ∧ MemEqOutside preMem s u ∧
        u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
        u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
        u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
        u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
        u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
        u.getReg .x22 = BitVec.ofNat 64 (auth0Carry l sibNd) ∧
        u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
        HbufTail u (remPos / 2 ^ htHeight l) cur)
      (fun s2b sibAns c1 hP1 _ => by
        obtain ⟨cB, ⟨hpc2b, _, h15, _, hregsB, hmemB, _, _⟩, _, _⟩ := hP1
        have hpc2b' : s2b.pc = 0x142c#64 := by
          rw [hpc2b]; simp only [s2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
        -- `j sh_got_sib` (`0x142c -> 0x1448`)
        have hstJ := symRun_reloc tSymSibJ tIndepSibJ tcSibJ s2b hpc2b' trivial
        set s3 := tSymSibJ.res.st.toState s2b (tSymSibJ.res.pc.eval s2b + (0x142c#64 - 0x1000#64))
        have hpc3 : s3.pc = 0x1448#64 := by simp only [s3, SymState.toState_pc, tSymSibJ.res, E.eval]; decide
        have hregsJ : RegsPreserved [] s2b s3 := SymState.regsPreserved tPresSibJ s2b _
        have hmemJ : ∀ a, s3.getMem a = s2b.getMem a := SymState.memEq_of_nil tMemNilSibJ s2b _
        have hregs_s1b : RegsPreserved [.x5, .x6, .x9, .x18, .x19, .x20, .x21, .x22, .x26, .x27] s s1b :=
          hregs1.trans hregs1b (by decide) (by decide)
        have hregs_j2 : RegsPreserved [.x1] s1b s2 :=
          (setReg_regsPreserved (by decide) s1b _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have r12 : RegsPreserved [.x1, .x5, .x6, .x9, .x18, .x19, .x20, .x21, .x22, .x26, .x27] s s2 :=
          hregs_s1b.trans hregs_j2 (by decide) (by decide)
        have hregs_s3 : RegsPreserved preClob s s3 :=
          (r12.trans (c := preClob) hregsB (by decide) (by decide)).trans hregsJ (fun _ h => h) (by simp)
        have hmem_s3 : MemEqOutside preMem s s3 := fun a ha => by
          rw [hmemJ, hmemB a (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · exact ha (0x1000, 0x11c0) (by simp [preMem])
            · exact ha (0x1200, 0x1220) (by simp [preMem])
            · exact ha (0x2800, 0x2980) (by simp [preMem])
            · exact ha (0x2a00, 0x2a10) (by simp [preMem])
            · rw [show SIGN_SEL_BASE.toNat = SIGN_SEL_LO from rfl]; exact ha (SIGN_SEL_LO - 32, SIGN_SEL_LO) (by simp [preMem])), hs2m]
        obtain ⟨u, hstU, hu⟩ := hCont s3 (merkleNodeOf sibAns.1) hpc3 (inMerkle_merkleNodeOf sibAns.1)
          ((hregsJ .x15 (by simp)).trans h15) hregs_s3 hmem_s3
          ((hregsJ .x18 (by simp)).trans ((hregsB .x18 (by decide)).trans ((hs2r .x18 (by decide)).trans ((hregs1b .x18 (by decide)).trans hs1_18))))
          ((hregsJ .x19 (by simp)).trans ((hregsB .x19 (by decide)).trans ((hs2r .x19 (by decide)).trans ((hregs1b .x19 (by decide)).trans hs1_19))))
          ((hregsJ .x20 (by simp)).trans ((hregsB .x20 (by decide)).trans ((hs2r .x20 (by decide)).trans ((hregs1b .x20 (by decide)).trans hs1_20))))
          ((hregsJ .x21 (by simp)).trans ((hregsB .x21 (by decide)).trans ((hs2r .x21 (by decide)).trans ((hregs1b .x21 (by decide)).trans hs1_21))))
          ((hregsJ .x26 (by simp)).trans ((hregsB .x26 (by decide)).trans ((hs2r .x26 (by decide)).trans ((hregs1b .x26 (by decide)).trans hs1_26))))
          ((hregsJ .x27 (by simp)).trans ((hregsB .x27 (by decide)).trans ((hs2r .x27 (by decide)).trans ((hregs1b .x27 (by decide)).trans hs1_27))))
        have hstJU : Steps signImage s2b 34 37 u := Steps.of_eq (hstJ.trans hstU) (by simp [tSymSibJ.res]) (by simp [tSymSibJ.res])
        refine (SimRun.of_steps_val (merkleNodeOf sibAns.1) hstJU).conseq le_rfl ?_
        rintro t' nd' c' ⟨rfl, rfl, rfl⟩ _
        exact ⟨le_rfl, le_rfl, hu⟩)
    refine hbind.conseq (by simp [tSymPre1.res, tSymSibPre.res]) ?_
    rintro u sibNd c ⟨s2b, sibAns, c1, c2, ⟨cB, ⟨_, _, _, _, _, _, hcsB, hccB⟩, _, rfl⟩, _, ⟨hcs2, hcc2, hu⟩, _, rfl⟩ _
    exact ⟨by simp only [ExecCost.add, tSymPre1.res, tSymSibPre.res]; omega,
      by simp only [ExecCost.add, tSymPre1.res, tSymSibPre.res]; omega, hu⟩
  · have hl3 : l = 3 := by omega
    have hmg : htMerged l = false := by unfold htMerged; simp [hm]
    rw [if_neg (by simp [hmg])]
    have hpc1 : s1.pc = 0x1430#64 := by
      simp only [s1, SymState.toState_pc, tSymPre1.res, E.eval, CmpOp.eval, hx3, hl3]; decide
    have hlf512 : remPos % 2 ^ htHeight l < 512 := by simpa [hl3, htHeight] using hleaf_lt
    have hsib512 : (remPos % 2 ^ htHeight l) ^^^ 1 < 512 :=
      Nat.xor_lt_two_pow (by omega : remPos % 2 ^ htHeight l < 2 ^ 9) (by decide : 1 < 2 ^ 9)
    have hslot := l3CacheAt_leafAt hstat.l3 hsib512
    have haddr := l3_sib_addr (remPos % 2 ^ htHeight l) hlf512
    have hoblL3 : tSymL3Sib.res.obligs s1 := by
      simp only [Result.obligs, tSymL3Sib.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_20,
        show (5#64 : Word).toNat % 64 = 5 from rfl]
      rw [haddr]
      exact accessValid_of_nat _ 8
        (by rw [l3SlotAddr_toNat (h := 0) (by decide) hsib512 (by decide)]; unfold l3SlotAddrNat MEMORY_BYTES; omega)
        (by rw [l3SlotAddr_toNat (h := 0) (by decide) hsib512 (by decide)]; unfold l3SlotAddrNat; omega)
    have hstL3 := symRun_reloc tSymL3Sib tIndepL3Sib tcL3Sib s1 hpc1 hoblL3
    set s3 := tSymL3Sib.res.st.toState s1 (tSymL3Sib.res.pc.eval s1 + (0x1430#64 - 0x1000#64))
    have hpc3 : s3.pc = 0x1448#64 := by simp only [s3, SymState.toState_pc, tSymL3Sib.res, E.eval]; decide
    have hregsL3 : RegsPreserved [.x5, .x6, .x15] s1 s3 := SymState.regsPreserved tPresL3Sib s1 _
    have hmemL3 : ∀ a, s3.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilL3Sib s1 _
    have hs3_15 : s3.getReg .x15 = nodeLo1 (merkleNodeOf (l3Cache.leafAt (htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1))) := by
      simp only [s3, SymState.toState_getReg, tSymL3Sib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_20,
        show (5#64 : Word).toNat % 64 = 5 from rfl, hmem1]
      rw [haddr]
      simpa [hl3, htHeight] using hslot.2.1
    obtain ⟨u, hstU, hu⟩ := hCont s3
      (merkleNodeOf (l3Cache.leafAt (htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1)))
      hpc3 (inMerkle_merkleNodeOf _) hs3_15
      (hregs1.trans hregsL3 (by decide) (by decide))
      (fun a _ => (hmemL3 a).trans (hmem1 a))
      ((hregsL3 .x18 (by decide)).trans hs1_18)
      ((hregsL3 .x19 (by decide)).trans hs1_19)
      ((hregsL3 .x20 (by decide)).trans hs1_20)
      ((hregsL3 .x21 (by decide)).trans hs1_21)
      ((hregsL3 .x26 (by decide)).trans hs1_26)
      ((hregsL3 .x27 (by decide)).trans hs1_27)
    refine (SimRun.of_steps_val _ ((hst1.trans hstL3).trans hstU)).conseq
      (by simp [tSymPre1.res, tSymL3Sib.res]) ?_
    rintro t' nd' c' ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simp [tSymPre1.res, tSymL3Sib.res], by simp [tSymPre1.res, tSymL3Sib.res], hu⟩

/-- The `CTRS` cells written by `sign_hwots_ok` (`CTRS[1 + l]` and `CTRS[6]`). -/
def okMem (l : Nat) : List (Nat × Nat) := [(0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388)]

theorem ctrs48_ne (l : Nat) (hl : l < 4) : (4992#64 : Word) ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

/-- Loop tail (`sh_layer_done`, `[347..351)`): `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`. -/
theorem htTail (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = 0x156c#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if l + 1 < 4 then 0x13e0#64 else 0x157c#64) ∧
      v.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧ v.getReg .x4 = u.getReg .x18 ∧
      RegsPreserved [.x3, .x4, .x5] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc tSymPost tIndepPost tcPost u hpc trivial
  refine ⟨_, hst, ?_, ?_, by simp [tSymPost.res, RegFile.get, E.eval], SymState.regsPreserved tPresPost u _,
    SymState.memEq_of_nil tMemNilPost u _⟩
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [SymState.toState_pc, tSymPost.res, E.eval, BinOp.eval, CmpOp.eval, hx3]; decide)
  · simp [tSymPost.res, RegFile.get, E.eval, BinOp.eval, hx3, bv_ofNat_add]

/-! ### 7. Layer facts, frames, list helpers -/

theorem ht_cfg (l : Nat) (hl : l < 4) :
    1 ≤ htHeight l ∧ htHeight l ≤ 10 ∧ 2 ≤ htL l ∧ htL l ≤ 24 ∧ 48 ≤ htOthBase l ∧ 3 ≤ htAuthBase l ∧
    8 + l < 13 + htOthBase l ∧ 13 + htOthBase l + htL l - 1 ≤ 141 + htAuthBase l ∧
    141 + htAuthBase l + htHeight l ≤ N_NARR ∧
    (l < 3 → 2 ^ htHeight l ≤ htN l) := by
  interval_cases l <;> decide

theorem leaf_pres (pos l : Nat) (hl : l < 4) (hpos : pos < POS_LIMIT) :
    pos / 2 ^ htBitOffset l % 2 ^ htHeight l < htN l := by
  unfold POS_LIMIT at hpos
  interval_cases l
  · simp only [htBitOffset, htHeight, htN]; omega
  · simp only [htBitOffset, htHeight, htN]; omega
  · simp only [htBitOffset, htHeight, htN]; omega
  · unfold HT_INST at hpos
    simp only [htBitOffset, htHeight, htN] at hpos ⊢
    have hq : pos / 2 ^ 28 < 416 := by omega
    rw [Nat.mod_eq_of_lt (by omega : pos / 2 ^ 28 < 2 ^ 9)]; exact hq

/-- Byte range of `NARR[i..j]` (inclusive). -/
def narrRng (i j : Nat) : Nat × Nat := (0x3000 + 32 * i, 0x3000 + 32 * j + 24)

/-- Memory written by `ht_build_tree` / `ht_sign_l3_leaf` for layer `l`. -/
def treeMem (l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2980), (0x2a00, 0x2a80),
   (SIGN_SEL_LO - 48, SIGN_SEL_LO),
   narrRng (8 + l) (8 + l),
   narrRng (13 + htOthBase l) (13 + htOthBase l + htL l - 2),
   narrRng (141 + htAuthBase l) (141 + htAuthBase l + htHeight l - 1)]

theorem treeMem_gap (l a : Nat) (h1 : 0x1220 ≤ a) (h2 : a < 0x1600) :
    ∀ r ∈ treeMem l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  simp only [treeMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SIGN_SEL_LO]; omega)

theorem hbtFrame_memEq {l leaf sI : Nat} (hl : l < 4) (hsI : sI < htL l) {u t : MachineState}
    (hsp : u.getReg .x2 = SIGN_SEL_BASE)
    (h : SignBuildTree.HbtMemFrame (u.getReg .x2) (SignBuildTree.hbtWritten (some leaf) l (13 + htOthBase l)
      (141 + htAuthBase l) sI (htL l) (htHeight l)) u t) :
    MemEqOutside (treeMem l) u t := by
  obtain ⟨hhi, hnarr⟩ := h
  obtain ⟨hh1, _, hL2, _⟩ := ht_cfg l hl
  intro a ha
  have h1 := ha (narrRng (8 + l) (8 + l)) (by simp [treeMem])
  have h2 := ha (narrRng (13 + htOthBase l) (13 + htOthBase l + htL l - 2)) (by simp [treeMem])
  have h3 := ha (narrRng (141 + htAuthBase l) (141 + htAuthBase l + htHeight l - 1)) (by simp [treeMem])
  simp only [narrRng] at h1 h2 h3
  by_cases hN : 0x3000 ≤ a.toNat ∧ a.toNat < 0x46c0
  · apply hnarr a hN.1 hN.2
    rintro j ⟨_, ⟨ci, hci, rfl⟩ | ⟨hh, hhh, rfl⟩⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · omega
  · apply hhi a (by omega)
    intro rng hrng
    rw [hsp] at hrng
    simp only [SignBuildTree.htBuildTreeMem, SignBuildTree.htBuildTreeScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · rw [show SIGN_SEL_BASE.toNat = SIGN_SEL_LO from rfl]; exact ha _ (by simp [treeMem])

theorem hsl3Frame_memEq {sI : Nat} (hsI : sI < 22) {u t : MachineState}
    (hsp : u.getReg .x2 = SIGN_SEL_BASE)
    (hnarr : SignBuildTree.NarrEqExcept (fun j => (∃ ci < 22, j = chainIdxNat 3 (13 + htOthBase 3) sI ci) ∨
      (∃ h < 9, j = (141 + htAuthBase 3) + h)) u t)
    (hhi : SignBuildTree.HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10),
      ((u.getReg .x2).toNat - 32, (u.getReg .x2).toNat)] u t) :
    MemEqOutside (treeMem 3) u t := by
  intro a ha
  have h1 : a.toNat < 0x3000 + 32 * 11 ∨ 0x3000 + 32 * 11 + 24 ≤ a.toNat := by
    simpa [narrRng] using ha (narrRng (8 + 3) (8 + 3)) (by simp [treeMem])
  have h2 : a.toNat < 0x3000 + 32 * 120 ∨ 0x3000 + 32 * 140 + 24 ≤ a.toNat := by
    simpa [narrRng, htOthBase, htL] using ha (narrRng (13 + htOthBase 3) (13 + htOthBase 3 + htL 3 - 2)) (by simp [treeMem])
  have h3 : a.toNat < 0x3000 + 32 * 172 ∨ 0x3000 + 32 * 180 + 24 ≤ a.toNat := by
    simpa [narrRng, htAuthBase, htHeight] using ha (narrRng (141 + htAuthBase 3) (141 + htAuthBase 3 + htHeight 3 - 1)) (by simp [treeMem])
  by_cases hN : 0x3000 ≤ a.toNat ∧ a.toNat < 0x46c0
  · apply hnarr a hN.1 hN.2
    rintro j (⟨ci, hci, rfl⟩ | ⟨hh, hhh, rfl⟩)
    · unfold chainIdxNat; rw [show htOthBase 3 = 107 from rfl]; split_ifs <;> omega
    · rw [show htAuthBase 3 = 31 from rfl]; omega
  · apply hhi a (by omega)
    intro rng hrng
    rw [hsp] at hrng
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl
    · have := ha (0x1000, 0x11c0) (by simp [treeMem]); omega
    · exact ha (0x1200, 0x1220) (by simp [treeMem])
    · have := ha (0x2a00, 0x2a80) (by simp [treeMem]); omega
    · have := ha (SIGN_SEL_LO - 48, SIGN_SEL_LO) (by simp [treeMem]); rw [show SIGN_SEL_BASE.toNat = SIGN_SEL_LO from rfl]; omega

theorem getD_removeAt (i j : Nat) (xs : List Node) (hi : i < xs.length) :
    (removeAt i xs).getD j 0 = if j < i then xs.getD j 0 else xs.getD (j + 1) 0 := by
  unfold removeAt
  have htl : (xs.take i).length = i := by simp; omega
  split_ifs with hj
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj,
      ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop, htl,
      ← List.getD_eq_getElem?_getD, show i + 1 + (j - i) = j + 1 by omega]

theorem length_removeAt (i : Nat) (xs : List Node) (hi : i < xs.length) :
    (removeAt i xs).length = xs.length - 1 := by
  unfold removeAt; simp; omega

theorem narr_removeAt {t : MachineState} {l ob sI : Nat} {chains : List Node} (hlen : chains.length = htL l)
    (hsI : sI < htL l) (h : ∀ ci < htL l, NarrAt t (chainIdxNat l ob sI ci) (chains.getD ci 0)) :
    ∀ j < htL l - 1, NarrAt t (ob + j) ((removeAt sI chains).getD j 0) := by
  intro j hj
  rw [getD_removeAt sI j chains (by omega)]
  split_ifs with hjs
  · have := h j (by omega)
    unfold chainIdxNat at this
    rwa [if_neg (by omega), if_neg (by omega), Nat.sub_zero] at this
  · have := h (j + 1) (by omega)
    unfold chainIdxNat at this
    rwa [if_neg (by omega), if_pos (by omega), show ob + (j + 1) - 1 = ob + j by omega] at this

theorem narrAt_of_eq {s t : MachineState} {j : Nat} {nd : Node} (hm : ∀ a, t.getMem a = s.getMem a)
    (h : NarrAt s j nd) : NarrAt t j nd :=
  ⟨(hm _).trans h.1, (hm _).trans h.2.1, (hm _).trans h.2.2⟩

theorem narrAtSign_of_eq {s t : MachineState} {j : Nat} {nd : Node} (hm : ∀ a, t.getMem a = s.getMem a)
    (h : SignSigCodec.NarrAtSign s j nd) : SignSigCodec.NarrAtSign t j nd := by
  unfold SignSigCodec.NarrAtSign at h ⊢
  cases hnc : SignSigCodec.narrCarryLayer j with
  | none =>
    rw [hnc] at h
    split_ifs at h ⊢
    · obtain ⟨a38, hM, hS, hN⟩ := h; exact ⟨a38, hM, hS, narrAt_of_eq hm hN⟩
    · exact narrAt_of_eq hm h
  | some l =>
    rw [hnc] at h
    obtain ⟨a0, hM, hS, hN⟩ := h
    exact ⟨a0, hM, hS, narrAt_of_eq hm hN⟩

theorem getD_app_left' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

theorem staticFree_okMem (l : Nat) (hl : l < 4) : ∀ r ∈ okMem l, StaticFree r := by
  intro r hr
  simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> (simp only [StaticFree, SIGN_SEL_LO]; omega)

theorem digits_toNat (i : Nat) (hi : i < 24) : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
  simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 8. The layer tree call (`ht_build_tree` + `j sh_layer_done` for `l < 3`, `ht_sign_l3_leaf` for `l = 3`) -/

def htTreeMaxSteps (l : Nat) : Nat :=
  if l < 3 then SignBuildTree.htBuildTreeMaxSteps (htHeight l) + 2 else 27001

def htTreeMaxCycles (l : Nat) : Nat :=
  if l < 3 then SignBuildTree.htBuildTreeMaxCycles (htHeight l) + 2 else 160001

/-- Postcondition of the layer's tree call (exiting at `sh_layer_done` = `0x156c`). -/
def TreePost (l _leaf sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node)
    (c : ExecCost) : Prop :=
  t.pc = 0x156c#64 ∧ (l < 3 → SignBuildTree.ChildAt t r.1.1 r.1.2) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  (∀ ci < htL l, NarrAt t (chainIdxNat l (13 + htOthBase l) sI ci) (r.2.2.getD ci 0)) ∧
  (∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (r.2.1.getD h 0) ∧ InMerkle (r.2.1.getD h 0)) ∧
  RegsPreserved hsl3Clob u t ∧ MemEqOutside (treeMem l) u t ∧
  c.steps ≤ htTreeMaxSteps l ∧ c.cycles ≤ htTreeMaxCycles l

theorem htTree (sk : SecretKey) (msg : Message) (l3Cache : MerkleTree)
    (l tree leaf sI : Nat) (v : WotsDigits)
    (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hv : wotsValidX l v) (u : MachineState)
    (hpc : u.pc = if l < 3 then 0x1560#64 else 0x1568#64)
    (hstat : SignStatic sk msg l3Cache u)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i)
    (htree3 : l = 3 → tree = 0) :
    SimRun signImage u (htLayerSignM (skSeedOf sk) l3Cache l tree leaf (htVf v)) (htTreeMaxSteps l)
      (fun t r c => TreePost l leaf sI u t r c) := by
  obtain ⟨hh1, hh2, _, _, _, _, hob, hab, habN, _⟩ := ht_cfg l hl
  have hsp := hstat.sp
  have hsI' : sI < htL l := hsI ▸ step1Idx_lt l v
  have hN : u.getMem (SignBuildTree.htNAddr l) = BitVec.ofNat 64 (htN l) := by
    have h := hstat.ht l hl
    simp only at h
    rw [← SignBuildTree.htNAddr_eq_table l hl]; exact h.2.2.2.2.2.2.2.2.2.2.1
  have hsp_al : (u.getReg .x2).toNat % 8 = 0 := by rw [hsp]; decide
  have hsp_lo : 0x6000 ≤ (u.getReg .x2).toNat - 48 := by rw [hsp]; decide
  have hsp_hi : (u.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [hsp]; decide
  have hvf : ∀ ci < htL l, htVf v ci ≤ htW l - 1 ∧
      (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci :=
    fun ci hci => ⟨htVf_le hv.1 ci hci, by rw [hdig ci hci]; rfl⟩
  by_cases hm : l < 3
  · rw [if_pos hm] at hpc
    have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    unfold htLayerSignM
    rw [if_pos hmg, SignBuildTree.treeTopM_eq_treeTopHM]
    -- `[344]`: `call ht_build_tree` (`ra = 0x1564`)
    have hj : Steps signImage u 1 1 ((u.setReg .x1 0x1564#64).setPC AutoLayout.SG_PC_ht_build_tree) :=
      Steps.of_jal_ra_code tcCbt 0 _ _ rfl rfl _ _ rfl (by decide) u (by rw [hpc]; rfl)
    set u1 := (u.setReg .x1 0x1564#64).setPC AutoLayout.SG_PC_ht_build_tree
    have hu1m : ∀ a, u1.getMem a = u.getMem a := fun a => by
      simp only [u1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hu1r : ∀ rg, rg ≠ .x1 → u1.getReg rg = u.getReg rg := fun rg h => by
      simp only [u1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
    have hsp1 : u1.getReg .x2 = SIGN_SEL_BASE := (hu1r .x2 (by decide)).trans hsp
    have hbt := SignBuildTree.htBuildTreeMerged_spec SignBuildTree.htBuildTreeLayout_sign (skSeedOf sk) l tree (htHeight l)
      (13 + htOthBase l) (141 + htAuthBase l) sI (some leaf) (some (htVf v)) hl (by omega) hh1 hh2
      (fun tl htl => by cases htl; exact hleaf) (fun tl htl => by cases htl; exact hpres) u1 rfl
      (by rw [hsp1]; decide) (by rw [hsp1]; decide) (by rw [hsp1]; decide)
      ((hu1r .x8 (by decide)).trans hx8) ((hu1r .x9 (by decide)).trans hx9)
      ((hu1r .x18 (by decide)).trans hx18) ((hu1r .x19 (by decide)).trans hx19)
      ((hu1r .x20 (by decide)).trans hx20) ((hu1r .x21 (by decide)).trans hx21)
      ((hu1r .x26 (by decide)).trans hx26) ((hu1r .x27 (by decide)).trans hx27)
      ((hu1m _).trans hstat.seed.1) ((hu1m _).trans hstat.seed.2) ((hu1m _).trans hN)
      (fun tl htl => ⟨hsI', hob, hab, habN, (hu1m _).trans hctr, htVf v, rfl,
        fun ci hci => ⟨(hvf ci hci).1, by rw [getByte_of_getMem (hu1m _)]; exact (hvf ci hci).2⟩⟩)
    have hrun1 := SimRun.steps_then hj hbt
    refine (SignHMsg.SimRun.then_steps_var (M := 1) hrun1 (fun t1 r c1 hP1 _ => by
      obtain ⟨cB, ⟨⟨hpcT, hch, _, hregs, hframe, htgt⟩, hcs, hcc⟩, _, rfl⟩ := hP1
      obtain ⟨hl1, hl2, hn1, hn2⟩ := htgt leaf rfl
      have hpc1 : t1.pc = 0x1564#64 := by
        rw [hpcT]; simp only [u1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
      have hstJ := symRun_reloc tSymJDone tIndepJDone tcJDone t1 hpc1 trivial
      set t2 := tSymJDone.res.st.toState t1 (tSymJDone.res.pc.eval t1 + (0x1564#64 - 0x1000#64))
      have hpc2 : t2.pc = 0x156c#64 := by simp only [t2, SymState.toState_pc, tSymJDone.res, E.eval]; decide
      have hregsJ : RegsPreserved [] t1 t2 := SymState.regsPreserved tPresJDone t1 _
      have hmemJ : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil tMemNilJDone t1 _
      have hregs_ju : RegsPreserved [.x1] u u1 :=
        (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have rU : RegsPreserved hsl3Clob u t2 :=
        (hregs_ju.trans hregs (by decide) (by decide)).trans hregsJ (fun _ h => h) (by simp)
      refine ⟨1, 1, t2, le_rfl, Steps.of_eq hstJ rfl rfl,
        hpc2, fun _ => SignBuildTree.ChildAt.of_eq hch hmemJ, hl1, hl2,
        fun ci hci => narrAt_of_eq hmemJ (hn1 ci hci),
        fun h hh => ⟨narrAt_of_eq hmemJ (hn2 h hh).1, (hn2 h hh).2⟩,
        rU, fun a ha => (hmemJ a).trans ((hbtFrame_memEq hl hsI' hsp1 hframe a ha).trans (hu1m a)),
        by simp only [ExecCost.add, htTreeMaxSteps, if_pos hm]; omega,
        by simp only [ExecCost.add, htTreeMaxCycles, if_pos hm]; omega⟩)).conseq
      (by simp only [htTreeMaxSteps, if_pos hm]; omega) (fun _ _ _ h _ => h)
  · have hl3 : l = 3 := by omega
    rw [if_neg hm] at hpc
    have hmg : htMerged l = false := by unfold htMerged; simp [hm]
    have htr0 : tree = 0 := htree3 hl3
    unfold htLayerSignM
    rw [if_neg (by simp [hmg]), hl3, htr0]
    -- `[346]`: `call ht_sign_l3_leaf` (`ra = 0x156c`)
    have hj : Steps signImage u 1 1 ((u.setReg .x1 0x156c#64).setPC HSL3) :=
      Steps.of_jal_ra_code tcL3 0 _ _ rfl rfl _ _ rfl (by decide) u (by rw [hpc]; rfl)
    set u1 := (u.setReg .x1 0x156c#64).setPC HSL3
    have hu1m : ∀ a, u1.getMem a = u.getMem a := fun a => by
      simp only [u1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hu1r : ∀ rg, rg ≠ .x1 → u1.getReg rg = u.getReg rg := fun rg h => by
      simp only [u1, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
    have hsp1 : u1.getReg .x2 = SIGN_SEL_BASE := (hu1r .x2 (by decide)).trans hsp
    have hlf512 : leaf < 512 := by rw [hl3] at hleaf; exact hleaf
    have hsI22 : sI < 22 := by rw [hl3] at hsI'; exact hsI'
    have hvf22 : ∀ ci < 22, htVf v ci ≤ 42 := fun ci hci => by
      have := (hvf ci (by rw [hl3]; exact hci)).1; rw [hl3] at this; exact this
    have hdig22 : ∀ ci < 22, (u1.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci := fun ci hci => by
      rw [getByte_of_getMem (hu1m _)]; exact (hvf ci (by rw [hl3]; exact hci)).2
    have hcache1 : L3CacheAt u1 l3Cache :=
      hstat.l3.of_memEqOutside (ranges := []) (fun a _ => hu1m a) (by simp)
    have hsl3 := htSignL3Leaf_spec (skSeedOf sk) l3Cache leaf (13 + htOthBase 3) (141 + htAuthBase 3) sI (htVf v)
      hlf512 (by decide) hsI22 (by decide) (by decide) (by decide) hvf22 u1 rfl
      (by rw [hsp1]; decide) (by rw [hsp1]; decide) (by rw [hsp1]; decide)
      (by rw [hu1r .x8 (by decide), hx8, hl3])
      (by rw [hu1r .x9 (by decide), hx9, hl3])
      (by rw [hu1r .x18 (by decide), hx18, htr0])
      ((hu1r .x20 (by decide)).trans hx20)
      (by rw [hu1r .x21 (by decide), hx21, hl3])
      (by rw [hu1r .x26 (by decide), hx26, hl3]; rfl)
      (by rw [hu1r .x27 (by decide), hx27, hl3]; rfl)
      ((hu1m _).trans hstat.seed.1) ((hu1m _).trans hstat.seed.2) hdig22 ((hu1m _).trans hctr) hcache1
    have hrun1 := SimRun.steps_then hj hsl3
    refine (SimRun.bind hrun1 (m₂ := 0)
      (P₂ := fun t₀ sv _ (t : MachineState) (r : (Node × Node) × List Node × List Node) (c : ExecCost) =>
        t = t₀ ∧ r = ((0, 0), l3Cache.authPath (htHeight 3) leaf, sv) ∧ c = ⟨0, 0, 0, 0⟩)
      (fun t₀ sv _ _ _ =>
        (SimRun.of_steps_val ((0, 0), l3Cache.authPath (htHeight 3) leaf, sv) (Steps.refl t₀)).conseq le_rfl
          (fun _ _ _ h _ => h))).conseq (by decide) ?_
    rintro t r c ⟨t₀, sv, c1, c2, ⟨cS, ⟨hpcT, _, hsvLen, hsvN, hauthN, hnarrEx, hhiEx, hregsS, hcsS, hccS⟩, _, rfl⟩,
      _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    have hpcT' : t.pc = 0x156c#64 := by
      rw [hpcT]; simp only [u1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
    have hlenA : (l3Cache.authPath (htHeight 3) leaf).length = htHeight 3 :=
      BuildL3Cache.authPath_length 9 leaf l3Cache u1 0 hcache1
    have hregs_ju : RegsPreserved [.x1] u u1 :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have rU : RegsPreserved hsl3Clob u t :=
      hregs_ju.trans hregsS (by decide) (fun _ h => h)
    have hmemU : MemEqOutside (treeMem 3) u t := fun a ha =>
      (hsl3Frame_memEq hsI22 hsp1 hnarrEx hhiEx a ha).trans (hu1m a)
    refine ⟨hpcT', fun h => absurd h (by decide), hlenA, hsvLen,
      fun ci hci => hsvN ci hci,
      fun h hh => ⟨hauthN h hh, authPath_inMerkle 9 leaf h l3Cache u1 0 hcache1 hh⟩,
      rU, hmemU,
      by simp only [ExecCost.add, show htTreeMaxSteps 3 = 27001 from rfl]; omega,
      by simp only [ExecCost.add, show htTreeMaxCycles 3 = 160001 from rfl]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignHtPre
