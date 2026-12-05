import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre
import ShrincsGolfCandidate.Bgs4.Machine.SignL3Leaf
import ShrincsGolfCandidate.Bgs4.Machine.Divmod128
import ShrincsGolfCandidate.Bgs4.Machine.DecodeWots

/-!
# `S = 2,889 B` signer: the hypertree phase of `_start` (`SignHt.lean`)

`signCode[215..324)` (`0x135c..0x1510`):

- word `215` `li gp, 0`;
- `sign_ht_loop` (word `216`, `0x1360`): load `HT_PARAMS[gp]` (`s3 = h`, `s10 = L`, `s11 = w - 1`, `s5 = maxCtr`),
  `s4 = leaf`, `s2 = tree`, branch `gp == 3` → `sht_pre_l3` (`0x13cc`):
  - `l < 3`: `call compute_single_ht_leaf(gp, tree, leaf^1, L, w-1)`, store `PreSibAt` at `0x51000..0x51018`, `j sht_pre_mod`;
  - `l = 3`: load `T_3[0][leaf^1]` from `0x20000`;
- `sht_pre_mod` (word `249`, `0x13e4`): load `a0 = htCarryP gp`, `call divmod_128_by_u32`, store `targetPay = a0` at
  `0x51020`, fill `HBUF[8..64)` from `CHILD`, set `s1 = hwBase`, `s0 = 0`;
- `sign_hwots_loop` (word `282`, `0x1468`): `w0 ← s1 | s0 << 24`, `ecall` (`H_wots`), `a0 = gp`, `a1 = [0x51020]`,
  `call decode_wots`, `bnez a0, sign_hwots_ok`, `s0 += 1`, `blt s0, s5, sign_hwots_loop`, `j memo_reject`;
- `sign_hwots_ok` (word `300`, `0x14b0`): `CTRS[6] ← step1Idx`, `CTRS[1 + gp] ← ctr`, branch `gp == 3` → `sht_do_l3`:
  - `l < 3`: load `s5 = OB, s0 = AB, s1 = gp`, `call ht_build_tree`, `j sht_layer_done`;
  - `l = 3`: `a0 = leaf`, `call compute_l3_signed_leaf`;
- `sht_layer_done` (word `320`, `0x1500`): `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`; falls through to
  `0x1510` (`call pack_sig`).

Main result: `ht_spec` (lockstep against `Scheme.signHtLoopE (skSeedOf sk) t3 4 pos cur [] [] [] []`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.Divmod128
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre
open ShrincsGolfCandidate.Bgs4.Machine.SignL3Leaf
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slices and blocks -/

/-- `signCode[i, i + n)`. -/
def hb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block tSymLi     := symRun {} (hb 215 1)  0x1000#64 4
shrincs_block tSymPre1   := symRun {} (hb 216 16) 0x1000#64 20
shrincs_block tSymPreCsl := symRun {} (hb 232 5)  0x1000#64 8
shrincs_block tSymPreSt  := symRun {} (hb 238 5)  0x1000#64 8
shrincs_block tSymPreL3  := symRun {} (hb 243 6)  0x1000#64 10
shrincs_block tSymPreMod := symRun {} (hb 249 5)  0x1000#64 8
shrincs_block tSymPreBuf := symRun {} (hb 255 27) 0x1000#64 36
shrincs_block tSymW      := symRun {} (hb 282 9)  0x1000#64 14
shrincs_block tSymMv     := symRun {} (hb 292 3)  0x1000#64 6
shrincs_block tSymBr     := symRun {} (hb 296 1)  0x1000#64 4
shrincs_block tSymNx     := symRun {} (hb 297 2)  0x1000#64 6
shrincs_block tSymJ      := symRun {} (hb 299 1)  0x1000#64 4
shrincs_block tSymOk1    := symRun {} (hb 300 9)  0x1000#64 12
shrincs_block tSymOk2    := symRun {} (hb 309 7)  0x1000#64 10
shrincs_block tSymJDone  := symRun {} (hb 317 1)  0x1000#64 4
shrincs_block tSymL3Pre  := symRun {} (hb 318 1)  0x1000#64 4
shrincs_block tSymPost   := symRun {} (hb 320 4)  0x1000#64 8

theorem tIndepLi     : allPcIndep (hb 215 1)  = true := rfl
theorem tIndepPre1   : allPcIndep (hb 216 16) = true := rfl
theorem tIndepPreCsl : allPcIndep (hb 232 5)  = true := rfl
theorem tIndepPreSt  : allPcIndep (hb 238 5)  = true := rfl
theorem tIndepPreL3  : allPcIndep (hb 243 6)  = true := rfl
theorem tIndepPreMod : allPcIndep (hb 249 5)  = true := rfl
theorem tIndepPreBuf : allPcIndep (hb 255 27) = true := rfl
theorem tIndepW      : allPcIndep (hb 282 9)  = true := rfl
theorem tIndepMv     : allPcIndep (hb 292 3)  = true := rfl
theorem tIndepBr     : allPcIndep (hb 296 1)  = true := rfl
theorem tIndepNx     : allPcIndep (hb 297 2)  = true := rfl
theorem tIndepJ      : allPcIndep (hb 299 1)  = true := rfl
theorem tIndepOk1    : allPcIndep (hb 300 9)  = true := rfl
theorem tIndepOk2    : allPcIndep (hb 309 7)  = true := rfl
theorem tIndepJDone  : allPcIndep (hb 317 1)  = true := rfl
theorem tIndepL3Pre  : allPcIndep (hb 318 1)  = true := rfl
theorem tIndepPost   : allPcIndep (hb 320 4)  = true := rfl

theorem tPresLi     : regFilePreserved [.x3] tSymLi.res.st.regs = true := rfl
theorem tPresPre1   : regFilePreserved [.x5, .x6, .x18, .x19, .x20, .x21, .x26, .x27] tSymPre1.res.st.regs = true := rfl
theorem tPresPreCsl : regFilePreserved [.x10, .x11, .x12, .x13, .x14] tSymPreCsl.res.st.regs = true := rfl
theorem tPresPreSt  : regFilePreserved [.x6] tSymPreSt.res.st.regs = true := rfl
theorem tPresPreL3  : regFilePreserved [.x6, .x7, .x14, .x15] tSymPreL3.res.st.regs = true := rfl
theorem tPresPreMod : regFilePreserved [.x5, .x6, .x10] tSymPreMod.res.st.regs = true := rfl
theorem tPresPreBuf : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x28] tSymPreBuf.res.st.regs = true := rfl
theorem tPresW      : regFilePreserved [.x5, .x6, .x10, .x11, .x12] tSymW.res.st.regs = true := rfl
theorem tPresMv     : regFilePreserved [.x6, .x10, .x11] tSymMv.res.st.regs = true := rfl
theorem tPresBr     : regFilePreserved [] tSymBr.res.st.regs = true := rfl
theorem tPresNx     : regFilePreserved [.x8] tSymNx.res.st.regs = true := rfl
theorem tPresJ      : regFilePreserved [] tSymJ.res.st.regs = true := rfl
theorem tPresOk1    : regFilePreserved [.x5, .x6] tSymOk1.res.st.regs = true := rfl
theorem tPresOk2    : regFilePreserved [.x5, .x6, .x8, .x9, .x21] tSymOk2.res.st.regs = true := rfl
theorem tPresJDone  : regFilePreserved [] tSymJDone.res.st.regs = true := rfl
theorem tPresL3Pre  : regFilePreserved [.x10] tSymL3Pre.res.st.regs = true := rfl
theorem tPresPost   : regFilePreserved [.x3, .x4, .x5] tSymPost.res.st.regs = true := rfl

theorem tMemNilLi     : tSymLi.res.st.mem = [] := rfl
theorem tMemNilPre1   : tSymPre1.res.st.mem = [] := rfl
theorem tMemNilPreCsl : tSymPreCsl.res.st.mem = [] := rfl
theorem tMemNilPreL3  : tSymPreL3.res.st.mem = [] := rfl
theorem tMemNilPreMod : tSymPreMod.res.st.mem = [] := rfl
theorem tMemNilMv     : tSymMv.res.st.mem = [] := rfl
theorem tMemNilBr     : tSymBr.res.st.mem = [] := rfl
theorem tMemNilNx     : tSymNx.res.st.mem = [] := rfl
theorem tMemNilJ      : tSymJ.res.st.mem = [] := rfl
theorem tMemNilOk2    : tSymOk2.res.st.mem = [] := rfl
theorem tMemNilJDone  : tSymJDone.res.st.mem = [] := rfl
theorem tMemNilL3Pre  : tSymL3Pre.res.st.mem = [] := rfl
theorem tMemNilPost   : tSymPost.res.st.mem = [] := rfl

theorem tcLi      : CodeAt signImage 0x135c#64 (hb 215 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre1    : CodeAt signImage 0x1360#64 (hb 216 16) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPreCsl  : CodeAt signImage 0x13a0#64 (hb 232 5)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCallCsl : CodeAt signImage 0x13b4#64 (hb 237 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPreSt   : CodeAt signImage 0x13b8#64 (hb 238 5)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPreL3   : CodeAt signImage 0x13cc#64 (hb 243 6)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPreMod  : CodeAt signImage 0x13e4#64 (hb 249 5)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCallDm  : CodeAt signImage 0x13f8#64 (hb 254 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPreBuf  : CodeAt signImage 0x13fc#64 (hb 255 27) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcW       : CodeAt signImage 0x1468#64 (hb 282 9)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcEcall   : CodeAt signImage 0x148c#64 (hb 291 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcMv      : CodeAt signImage 0x1490#64 (hb 292 3)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCdw     : CodeAt signImage 0x149c#64 (hb 295 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr      : CodeAt signImage 0x14a0#64 (hb 296 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcNx      : CodeAt signImage 0x14a4#64 (hb 297 2)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJ       : CodeAt signImage 0x14ac#64 (hb 299 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk1     : CodeAt signImage 0x14b0#64 (hb 300 9)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk2     : CodeAt signImage 0x14d4#64 (hb 309 7)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCbt     : CodeAt signImage 0x14f0#64 (hb 316 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJDone   : CodeAt signImage 0x14f4#64 (hb 317 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcL3Pre   : CodeAt signImage 0x14f8#64 (hb 318 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCl3     : CodeAt signImage 0x14fc#64 (hb 319 1)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPost    : CodeAt signImage 0x1500#64 (hb 320 4)  := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_htLoop     : AutoLayout.SG_PC_sign_ht_loop    = 0x1360#64 := rfl
theorem pc_hwLoop     : AutoLayout.SG_PC_sign_hwots_loop = 0x1468#64 := rfl
theorem pc_hwOk       : AutoLayout.SG_PC_sign_hwots_ok   = 0x14b0#64 := rfl
theorem pc_memoReject : AutoLayout.SG_PC_memo_reject     = 0x2b6c#64 := rfl

/-! ### 2. Helpers -/

theorem sh1  : (1#64 : Word).toNat % 64 = 1 := rfl
theorem sh3  : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh5  : (5#64 : Word).toNat % 64 = 5 := rfl
theorem sh7  : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh8  : (8#64 : Word).toNat % 64 = 8 := rfl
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
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11376#64) = BitVec.ofNat 64 (htCarryP l) := by
  have h := ht l hl
  simp only at h
  obtain ⟨h0, h1, h2, _, _, _, _, _, h8, h9, _, _, _, h13, h14⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (11264#64 : Word) = BitVec.ofNat 64 (11264 + 0) from rfl, htp_addr l 0 hl (by omega),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0
  · rw [show (11272#64 : Word) = BitVec.ofNat 64 (11264 + 8) from rfl, htp_addr l 8 hl (by omega)]; exact h1
  · rw [show (11280#64 : Word) = BitVec.ofNat 64 (11264 + 16) from rfl, htp_addr l 16 hl (by omega)]; exact h2
  · rw [show (11328#64 : Word) = BitVec.ofNat 64 (11264 + 64) from rfl, htp_addr l 64 hl (by omega)]; exact h8
  · rw [show (11336#64 : Word) = BitVec.ofNat 64 (11264 + 72) from rfl, htp_addr l 72 hl (by omega)]; exact h9
  · rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, htp_addr l 104 hl (by omega)]; exact h13
  · rw [show (11376#64 : Word) = BitVec.ofNat 64 (11264 + 112) from rfl, htp_addr l 112 hl (by omega)]; exact h14

theorem htCarryP_lt32 (l : Nat) (hl : l < 4) : htCarryP l < 2 ^ 32 := by
  interval_cases l <;> decide

theorem decodeHWotsFor_valid {l target : Nat} {a : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsFor l target a = some v) : wotsValid l v := by
  unfold decodeHWotsFor at h
  cases hc : decodeHWotsCarry l a with
  | none => rw [hc] at h; cases h
  | some p =>
    rcases p with ⟨v', pay⟩; rw [hc] at h; dsimp only at h
    split_ifs at h with hp
    · cases h; exact (decodeHWotsCarry_valid hc).1

theorem bv_mask_eq (a h : Nat) (ha : a < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 a &&& (1#64 <<< ((BitVec.ofNat 64 h).toNat % 64) + 0xffffffffffffffff#64) =
      BitVec.ofNat 64 (a % 2 ^ h) := by
  have h2 : 2 ^ h < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hh
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hm : (1#64 <<< ((BitVec.ofNat 64 h).toNat % 64) + 0xffffffffffffffff#64) = BitVec.ofNat 64 (2 ^ h - 1) := by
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

theorem bv_xor_one (x : Nat) (hx : x < 4096) :
    BitVec.ofNat 64 x ^^^ 1#64 = BitVec.ofNat 64 (x ^^^ 1) := by
  have hx1 : x ^^^ 1 < 4096 := Nat.xor_lt_two_pow (n := 12) hx (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact (Nat.mod_eq_of_lt (by omega)).symm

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

/-! ### 3. The ideal layer body -/

/-- One HT layer of `signHtLoopE` (pre-sibling + carry target, counter search, layer tree/L3 leaf). -/
def htLayerM (skSeed : BitVec 128) (t3 : Nat → Nat → Node) (l remPos : Nat) (cur : Node × Node) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let hl := htHeight l
  let leaf := remPos % 2 ^ hl
  let tree := remPos / 2 ^ hl
  let (sibAns, targetPay) ← htPreSibM skSeed t3 l tree leaf
  let found ← searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsFor l targetPay) (htMaxCtr l) 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← htLayerSignCarryM skSeed t3 l tree leaf (htVf vHt) sibAns
      pure (some (ctrL, vHt, r))

theorem signHtLoopE_succ (skSeed : BitVec 128) (t3 : Nat → Nat → Node) (rem remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) :
    signHtLoopE skSeed t3 (rem + 1) remPos cur s1s oths auths ctrs =
      (htLayerM skSeed t3 (D_LAYERS - (rem + 1)) remPos cur >>= fun o =>
        match o with
        | none => pure (Sum.inl (D_LAYERS - (rem + 1)))
        | some (ctrL, vHt, r) =>
            signHtLoopE skSeed t3 rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) r.1
              (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
              (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) r.2.2)
              (auths ++ r.2.1) (ctrL :: ctrs)) := by
  simp only [signHtLoopE, htLayerM, bind_assoc]
  congr 1; funext pre
  congr 1; funext found
  rcases found with _ | ⟨ctrL, vHt⟩
  · simp
  · simp only [bind_assoc, pure_bind]

/-! ### 4. Pre-sibling + carry target (`sign_ht_loop` → `sign_hwots_loop`) -/

def preSibClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x26, .x27, .x28, .x29, .x30, .x31]

def preSibMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
   (0x51000, 0x51028), (DATA_LO - 80, DATA_LO)]

theorem staticFree_preSibMem : ∀ r ∈ preSibMem, StaticFree r := by
  intro r hr
  simp only [preSibMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [StaticFree, DATA_LO]; omega)

/-- `HBUF w1..w7` of the merged `H_wots` query. -/
def HbufTail (s : MachineState) (tree : Nat) (cur : Node × Node) : Prop :=
  s.getMem 4104#64 = BitVec.ofNat 64 tree ∧ s.getMem 4112#64 = nodeLo0 cur.1 ∧
  s.getMem 4120#64 = nodeLo1 cur.1 ∧ s.getMem 4128#64 = nodeLo0 cur.2 ∧
  s.getMem 4136#64 = nodeLo1 cur.2 ∧ s.getMem 4144#64 = 0#64 ∧ s.getMem 4152#64 = 0#64

def PRE_SIB_STEPS : Nat := 55000 + DIVMOD128_STEPS + 60
def PRE_SIB_CYCLES : Nat := 314000 + DIVMOD128_CYCLES + 60

theorem htPreSib (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (l remPos : Nat)
    (cur : Node × Node) (hl : l < 4) (hrp : remPos < 2 ^ 37)
    (hlf_lt : remPos % 2 ^ htHeight l < 2 ^ htHeight l)
    (s : MachineState) (hpc : s.pc = 0x1360#64) (hstat : SignStatic sk msg t3 s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    let leaf := remPos % 2 ^ htHeight l
    let tree := remPos / 2 ^ htHeight l
    SimRun signImage s (htPreSibM (skSeedOf sk) t3 l tree leaf) PRE_SIB_STEPS
      (fun u res c =>
        c.steps ≤ PRE_SIB_STEPS ∧ c.cycles ≤ PRE_SIB_CYCLES ∧
        u.pc = 0x1468#64 ∧
        RegsPreserved preSibClob s u ∧ MemEqOutside preSibMem s u ∧
        u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l leaf cur ∧
        u.getReg .x18 = BitVec.ofNat 64 tree ∧
        u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
        u.getReg .x20 = BitVec.ofNat 64 leaf ∧
        u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
        u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
        HbufTail u tree cur ∧
        u.getMem 0x51020#64 = BitVec.ofNat 64 res.2 ∧ res.2 < htCarryP l ∧
        (l < 3 → BuildTree.PreSibAt u (merkleNodeOf res.1))) := by
  intro leaf tree
  obtain ⟨m0, mL, mW, mM, _, _, mP⟩ := htp_mem s l hl hstat.ht
  have hh : htHeight l < 64 := by interval_cases l <;> decide
  have hW : 1 ≤ htW l ∧ htW l < 0x10000000 := by interval_cases l <;> decide
  have h2h : 2 ^ htHeight l ≤ 1024 := by interval_cases l <;> decide
  have hlf4 : leaf < 4096 := by omega
  have hobl1 : tSymPre1.res.obligs s := by
    simp only [Result.obligs, tSymPre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, sh7]
    exact ⟨htp_valid l 64 hl (by omega) (by omega), htp_valid l 16 hl (by omega) (by omega),
      htp_valid l 8 hl (by omega) (by omega), htp_valid l 0 hl (by omega) (by omega)⟩
  have hst1 := symRun_reloc tSymPre1 tIndepPre1 tcPre1 s hpc hobl1
  set s1 := tSymPre1.res.st.toState s (tSymPre1.res.pc.eval s + (0x1360#64 - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x18, .x19, .x20, .x21, .x26, .x27] s s1 := SymState.regsPreserved tPresPre1 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilPre1 s _
  have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 l := (hreg1 .x3 (by decide)).trans hx3
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 tree := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_shr_eq remPos (htHeight l) (by omega) hh
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, m0]
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 leaf := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_mask_eq remPos (htHeight l) (by omega) hh
  have hs1_21 : s1.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mM]
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 (htL l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mL]
  have hs1_27 : s1.getReg .x27 = BitVec.ofNat 64 (htW l - 1) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mW]
    exact BgsOwnerBase.bv_ofNat_sub1_small hW.1 hW.2
  -- Common tail from `sht_pre_mod` (`0x13e4`) to `sign_hwots_loop` (`0x1468`)
  have hmod_tail : ∀ (u0 : MachineState) (nd : Node),
      nd.toNat < 2 ^ 128 →
      u0.pc = 0x13e4#64 →
      u0.getReg .x3 = BitVec.ofNat 64 l →
      u0.getReg .x14 = nodeLo0 nd → u0.getReg .x15 = nodeLo1 nd →
      u0.getReg .x18 = BitVec.ofNat 64 tree → u0.getReg .x20 = BitVec.ofNat 64 leaf →
      HtParamsTableAt u0 → BuildTree.ChildAt u0 cur.1 cur.2 →
      ∃ u, Steps signImage u0 (5 + 1 + DIVMOD128_STEPS + 27) (5 + 1 + DIVMOD128_CYCLES + 27) u ∧
        u.pc = 0x1468#64 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x14, .x15, .x16, .x28, .x29] u0 u ∧
        MemEqOutside [(0x1008, 0x1040), (0x51020, 0x51028)] u0 u ∧
        u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l leaf cur ∧
        HbufTail u tree cur ∧ u.getMem 0x51020#64 = BitVec.ofNat 64 (nd.toNat % htCarryP l) := by
    intro u0 nd hnd hpc0 hu3 hu14 hu15 hu18 hu20 hht0 hch0
    have mP0 := (htp_mem u0 l hl hht0).2.2.2.2.2.2
    have hoblM : tSymPreMod.res.obligs u0 := by
      simp only [Result.obligs, tSymPreMod.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu3, sh7]
      exact htp_valid l 112 hl (by omega) (by omega)
    have hstM := symRun_reloc tSymPreMod tIndepPreMod tcPreMod u0 hpc0 hoblM
    set u1 := tSymPreMod.res.st.toState u0 (tSymPreMod.res.pc.eval u0 + (0x13e4#64 - 0x1000#64))
    have hregM : RegsPreserved [.x5, .x6, .x10] u0 u1 := SymState.regsPreserved tPresPreMod u0 _
    have hmemM : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil tMemNilPreMod u0 _
    have hpc1 : u1.pc = 0x13f8#64 := by simp only [u1, SymState.toState_pc, tSymPreMod.res, E.eval]; decide
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (htCarryP l) := by
      simp only [u1, SymState.toState_getReg, tSymPreMod.res, RegFile.get, E.eval, BinOp.eval, hu3, sh7, mP0]
    have hjDm : Steps signImage u1 1 1 ((u1.setReg .x1 0x13fc#64).setPC AutoLayout.SG_PC_divmod_128_by_u32) :=
      Steps.of_jal_ra_code tcCallDm 0 0x109010ef#32 _ rfl rfl _ _ rfl (by decide) u1 (by rw [hpc1]; rfl)
    set u2 := (u1.setReg .x1 0x13fc#64).setPC AutoLayout.SG_PC_divmod_128_by_u32
    have hu2r : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
      simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr)
    have hu2m : ∀ a, u2.getMem a = u0.getMem a := fun a => by
      simp only [u2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM]
    obtain ⟨u3, hstDm, hpc3_raw, hu3_10, _, _, _, hregDm, hmemDm⟩ :=
      divmod128ByU32_node AutoLayout.codeAt_SG_divmod_128_by_u32 nd hnd (htCarryP l) (htCarryP_pos l)
        (htCarryP_lt32 l hl) u2 rfl
        ((hu2r .x14 (by decide)).trans ((hregM .x14 (by decide)).trans hu14))
        ((hu2r .x15 (by decide)).trans ((hregM .x15 (by decide)).trans hu15))
        ((hu2r .x10 (by decide)).trans hu1_10)
    have hpc3 : u3.pc = 0x13fc#64 := by
      rw [hpc3_raw]; simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
    have hmem03 : ∀ a, u3.getMem a = u0.getMem a := fun a => (hmemDm a).trans (hu2m a)
    have hreg03 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29] u0 u3 := fun r hr => by
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hregDm r (by intro h; apply hr; simp [divmod128Clob] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hu2r r h1, hregM r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl <;> decide)]
    have hstBuf := symRun_reloc tSymPreBuf tIndepPreBuf tcPreBuf u3 hpc3 trivial
    set u4 := tSymPreBuf.res.st.toState u3 (tSymPreBuf.res.pc.eval u3 + (0x13fc#64 - 0x1000#64))
    have hregBuf : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x28] u3 u4 := SymState.regsPreserved tPresPreBuf u3 _
    have hmemBuf : MemEqOutside [(0x1008, 0x1040), (0x51020, 0x51028)] u3 u4 := by
      apply SymState.memEqOutside u3 _
      intro kv hkv a ha
      have h0 := ha (0x1008, 0x1040) (by simp)
      have h1 := ha (0x51020, 0x51028) (by simp)
      simp only [tSymPreBuf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        (simp only [Addr.eval]; intro heq; rw [heq] at h0 h1; simp at h0 h1)
    have hch3 : BuildTree.ChildAt u3 cur.1 cur.2 := BuildTree.ChildAt.of_eq hch0 hmem03
    have hc16 : u3.getMem 10832#64 = BitVec.ofNat 64 (nodeHiBit cur.1) := by
      rw [show (10832#64 : Word) = ADDR_CHILD + 16#64 by decide]; exact hch3.2.2.1
    have hc48 : u3.getMem 10864#64 = BitVec.ofNat 64 (nodeHiBit cur.2) := by
      rw [show (10864#64 : Word) = ADDR_CHILD + 48#64 by decide]; exact hch3.2.2.2.2.2
    have hu3_3 : u3.getReg .x3 = BitVec.ofNat 64 l := (hreg03 .x3 (by decide)).trans hu3
    have hu3_18 : u3.getReg .x18 = BitVec.ofNat 64 tree := (hreg03 .x18 (by decide)).trans hu18
    have hu3_20 : u3.getReg .x20 = BitVec.ofNat 64 leaf := (hreg03 .x20 (by decide)).trans hu20
    have hstM_eq : tSymPreMod.res.steps = 5 := rfl
    have hcyM_eq : tSymPreMod.res.cycles = 5 := rfl
    have hstB_eq : tSymPreBuf.res.steps = 27 := rfl
    have hcyB_eq : tSymPreBuf.res.cycles = 27 := rfl
    refine ⟨u4, Steps.of_eq (((hstM.trans hjDm).trans hstDm).trans hstBuf)
        (by rw [hstM_eq, hstB_eq]) (by rw [hcyM_eq, hcyB_eq]),
      by simp only [u4, SymState.toState_pc, tSymPreBuf.res, E.eval]; decide,
      hreg03.trans hregBuf (by decide) (by decide),
      fun a ha => (hmemBuf a ha).trans (hmem03 a),
      by simp [u4, tSymPreBuf.res, RegFile.get, E.eval], ?_, ?_, ?_⟩
    · have h9 : u4.getReg .x9 = ((((u3.getMem 10832#64 ||| (u3.getMem 10864#64 <<< 1)) <<< 48) ||| 4#64) |||
          (u3.getReg .x3 <<< 8)) ||| (u3.getReg .x20 <<< 12) := by
        simp only [u4, SymState.toState_getReg, tSymPreBuf.res, RegFile.get, E.eval, BinOp.eval, sh1, sh8, sh12, sh48]
      rw [h9, hc16, hc48, hu3_3, hu3_20]; rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [u4, tSymPreBuf.res, memEval, Addr.eval, E.eval, hu3_18]
      · rw [← hch3.1]; simp [u4, tSymPreBuf.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · rw [← hch3.2.1]; simp [u4, tSymPreBuf.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · rw [← hch3.2.2.2.1]; simp [u4, tSymPreBuf.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · rw [← hch3.2.2.2.2.1]; simp [u4, tSymPreBuf.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
      · simp [u4, tSymPreBuf.res, memEval, Addr.eval, E.eval]
      · simp [u4, tSymPreBuf.res, memEval, Addr.eval, E.eval]
    · simp only [u4, SymState.toState_getMem, tSymPreBuf.res, memEval, Addr.eval, E.eval, hu3_10, ↓reduceIte]
      repeat (rw [if_neg (by decide)])
  -- Branch on `l < 3` vs `l = 3`
  rw [show htPreSibM (skSeedOf sk) t3 l tree leaf =
    if htMerged l then (leafM (skSeedOf sk) l tree (leaf ^^^ 1) none >>= fun p =>
      pure (p.1, (merkleNodeOf p.1).toNat % htCarryP l))
    else pure (0#256, (t3 0 (leaf ^^^ 1)).toNat % htCarryP l) by unfold htPreSibM; rfl]
  by_cases hl3 : l < 3
  · have hmg : htMerged l = true := by unfold htMerged; simp [hl3]
    rw [if_pos hmg]
    have hpc1 : s1.pc = 0x13a0#64 := by
      have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases this with rfl | rfl | rfl <;>
        (simp only [s1, SymState.toState_pc, tSymPre1.res, E.eval, BinOp.eval, CmpOp.eval, hx3]; decide)
    have hstCslP := symRun_reloc tSymPreCsl tIndepPreCsl tcPreCsl s1 hpc1 trivial
    set s2 := tSymPreCsl.res.st.toState s1 (tSymPreCsl.res.pc.eval s1 + (0x13a0#64 - 0x1000#64))
    have hreg2 : RegsPreserved [.x10, .x11, .x12, .x13, .x14] s1 s2 := SymState.regsPreserved tPresPreCsl s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilPreCsl s1 _
    have hpc2 : s2.pc = 0x13b4#64 := by simp only [s2, SymState.toState_pc, tSymPreCsl.res, E.eval]; decide
    have hjCsl : Steps signImage s2 1 1 ((s2.setReg .x1 0x13b8#64).setPC AutoLayout.SG_PC_compute_single_ht_leaf) :=
      Steps.of_jal_ra_code tcCallCsl 0 0x1b9010ef#32 _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2]; rfl)
    set s3 := (s2.setReg .x1 0x13b8#64).setPC AutoLayout.SG_PC_compute_single_ht_leaf
    have hs3r : ∀ r, r ≠ .x1 → s3.getReg r = s2.getReg r := fun r hr => by
      simp only [s3, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr)
    have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => by
      simp only [s3, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2, hmem1]
    have hsp3 : s3.getReg .x2 = WOTS_DP_BASE := by
      rw [hs3r .x2 (by decide), hreg2 .x2 (by decide), hreg1 .x2 (by decide), hstat.sp]
    have hlf_xor : leaf ^^^ 1 < 4096 := Nat.xor_lt_two_pow (n := 12) hlf4 (by decide)
    have hcsl := computeSingleHtLeaf_spec (skSeedOf sk) l tree (leaf ^^^ 1) hl hlf_xor s3 rfl
      (by rw [hsp3]; decide) (by rw [hsp3]; decide) (by rw [hsp3]; decide)
      (by rw [hs3r .x10 (by decide)]; simp [s2, tSymPreCsl.res, RegFile.get, E.eval, hs1_3])
      (by rw [hs3r .x11 (by decide)]; simp [s2, tSymPreCsl.res, RegFile.get, E.eval, hs1_18])
      (by rw [hs3r .x12 (by decide)]; simp only [s2, SymState.toState_getReg, tSymPreCsl.res, RegFile.get, E.eval, BinOp.eval, hs1_20]; exact bv_xor_one leaf hlf4)
      (by rw [hs3r .x13 (by decide)]; simp [s2, tSymPreCsl.res, RegFile.get, E.eval, hs1_26])
      (by rw [hs3r .x14 (by decide)]; simp [s2, tSymPreCsl.res, RegFile.get, E.eval, hs1_27])
      (by rw [hs3m]; exact hstat.seed.1) (by rw [hs3m]; exact hstat.seed.2)
    have hst03 : Steps signImage s 22 22 s3 :=
      Steps.of_eq ((hst1.trans hstCslP).trans hjCsl) rfl rfl
    have hreg03 : RegsPreserved preSibClob s s3 := fun r hr => by
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hs3r r h1, hreg2 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide),
          hreg1 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    refine (SimRun.steps_then hst03
      (SimRun.bind (m₂ := 5 + (5 + 1 + DIVMOD128_STEPS + 27))
        (P₂ := fun _ _ _ u res c =>
          c.steps ≤ 5 + (5 + 1 + DIVMOD128_STEPS + 27) ∧ c.cycles ≤ 5 + (5 + 1 + DIVMOD128_CYCLES + 27) ∧
          u.pc = 0x1468#64 ∧ RegsPreserved preSibClob s u ∧ MemEqOutside preSibMem s u ∧
          u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l leaf cur ∧
          u.getReg .x18 = BitVec.ofNat 64 tree ∧ u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
          u.getReg .x20 = BitVec.ofNat 64 leaf ∧ u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
          u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
          HbufTail u tree cur ∧ u.getMem 0x51020#64 = BitVec.ofNat 64 res.2 ∧ res.2 < htCarryP l ∧
          (l < 3 → BuildTree.PreSibAt u (merkleNodeOf res.1)))
        hcsl (fun s4 pRes _ ⟨hs4_pc_raw, _, hs4_14, hs4_15, hs4_16, _, hregC, hmemC, _, _⟩ _ => by
        have hs4_pc : s4.pc = 0x13b8#64 := by
          rw [hs4_pc_raw]; simp only [s3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
        have hstSt := symRun_reloc tSymPreSt tIndepPreSt tcPreSt s4 hs4_pc trivial
        set s5 := tSymPreSt.res.st.toState s4 (tSymPreSt.res.pc.eval s4 + (0x13b8#64 - 0x1000#64))
        have hregSt : RegsPreserved [.x6] s4 s5 := SymState.regsPreserved tPresPreSt s4 _
        have hpc5 : s5.pc = 0x13e4#64 := by simp only [s5, SymState.toState_pc, tSymPreSt.res, E.eval]; decide
        have hmemSt : MemEqOutside [(0x51000, 0x51018)] s4 s5 := by
          apply SymState.memEqOutside s4 _
          intro kv hkv a ha; have h0 := ha (0x51000, 0x51018) (by simp)
          simp only [tSymPreSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl|rfl|rfl <;> (simp only [Addr.eval]; intro heq; rw [heq] at h0; simp at h0)
        have hpresib5 : BuildTree.PreSibAt s5 (merkleNodeOf pRes.1) := by
          refine ⟨?_, ?_, ?_⟩
          · simp [s5, BuildTree.ADDR_PRESIB, tSymPreSt.res, memEval, Addr.eval, E.eval, hs4_14]
          · simp [s5, BuildTree.ADDR_PRESIB, tSymPreSt.res, memEval, Addr.eval, E.eval, hs4_15]
          · simp [s5, BuildTree.ADDR_PRESIB, tSymPreSt.res, memEval, Addr.eval, E.eval, hs4_16]
        have hmem_s_5 : MemEqOutside preSibMem s s5 := fun a ha => by
          rw [hmemSt a (fun r hr => by simp at hr; rw [hr]; have := ha (0x51000, 0x51028) (by simp [preSibMem]); omega),
              hmemC a (fun r hr => by
                rw [hsp3] at hr; simp [cslMem, WOTS_DP_BASE, DATA_LO] at hr
                rcases hr with rfl|rfl|rfl|rfl|rfl
                · exact ha (0x1000, 0x11c0) (by simp [preSibMem])
                · exact ha (0x1200, 0x1220) (by simp [preSibMem])
                · exact ha (0x2800, 0x2980) (by simp [preSibMem])
                · exact ha (0x2a00, 0x2a10) (by simp [preSibMem])
                · exact ha (DATA_LO - 80, DATA_LO) (by simp [preSibMem, DATA_LO])),
              hs3m a]
        have hreg_s_5 : RegsPreserved preSibClob s s5 :=
          (hreg03.trans hregC (fun _ h => h) (by decide)).trans hregSt (fun _ h => h) (by decide)
        have hstat5 : SignStatic sk msg t3 s5 :=
          hstat.of_memEqOutside (hreg_s_5 .x2 (by decide)) hmem_s_5 staticFree_preSibMem
        have hch5 : BuildTree.ChildAt s5 cur.1 cur.2 := by
          have hk : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a80 → s5.getMem a = s.getMem a := fun a h1 h2 =>
            hmem_s_5 a (fun r hr => by simp [preSibMem, DATA_LO] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
          exact ⟨(hk _ (by decide) (by decide)).trans hch.1, (hk _ (by decide) (by decide)).trans hch.2.1,
            (hk _ (by decide) (by decide)).trans hch.2.2.1, (hk _ (by decide) (by decide)).trans hch.2.2.2.1,
            (hk _ (by decide) (by decide)).trans hch.2.2.2.2.1, (hk _ (by decide) (by decide)).trans hch.2.2.2.2.2⟩
        have hs5_kept : ∀ r, r ∉ cslClob → r ≠ .x1 → r ∉ [.x10, .x11, .x12, .x13, .x14] → r ≠ .x6 → s5.getReg r = s1.getReg r :=
          fun r h1 h2 h3 h4 => by rw [hregSt r (by simp [h4]), hregC r h1, hs3r r h2, hreg2 r h3]
        obtain ⟨u, hstU, hpcU, hregU, hmemU, hu8, hu9, htailU, huPay⟩ :=
          hmod_tail s5 (merkleNodeOf pRes.1) (merkleNodeOf_toNat_lt pRes.1) hpc5
            ((hs5_kept .x3 (by decide) (by decide) (by decide) (by decide)).trans hs1_3)
            ((hregSt .x14 (by decide)).trans hs4_14) ((hregSt .x15 (by decide)).trans hs4_15)
            ((hs5_kept .x18 (by decide) (by decide) (by decide) (by decide)).trans hs1_18)
            ((hs5_kept .x20 (by decide) (by decide) (by decide) (by decide)).trans hs1_20)
            hstat5.ht hch5
        have hst4u : Steps signImage s4 (5 + (5 + 1 + DIVMOD128_STEPS + 27)) (5 + (5 + 1 + DIVMOD128_CYCLES + 27)) u :=
          Steps.of_eq (hstSt.trans hstU) rfl rfl
        refine (SimRun.of_steps_val (pRes.1, (merkleNodeOf pRes.1).toNat % htCarryP l) hst4u).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        have hmem_s_u : MemEqOutside preSibMem s t := fun a ha => by
          rw [hmemU a (fun r hr => by simp at hr; rcases hr with rfl|rfl; (have := ha (0x1000, 0x11c0) (by simp [preSibMem]); omega); (have := ha (0x51000, 0x51028) (by simp [preSibMem]); omega)),
              hmem_s_5 a ha]
        have hpresibU : BuildTree.PreSibAt t (merkleNodeOf pRes.1) := by
          have hk : ∀ a : Word, 0x51000 ≤ a.toNat → a.toNat < 0x51018 → t.getMem a = s5.getMem a := fun a h1 h2 =>
            hmemU a (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> omega)
          exact ⟨(hk _ (by decide) (by decide)).trans hpresib5.1,
                 (hk _ (by decide) (by decide)).trans hpresib5.2.1,
                 (hk _ (by decide) (by decide)).trans hpresib5.2.2⟩
        refine ⟨le_rfl, le_rfl, hpcU, hreg_s_5.trans hregU (fun _ h => h) (by decide), hmem_s_u,
          hu8, hu9,
          (hregU .x18 (by decide)).trans ((hs5_kept .x18 (by decide) (by decide) (by decide) (by decide)).trans hs1_18),
          (hregU .x19 (by decide)).trans ((hs5_kept .x19 (by decide) (by decide) (by decide) (by decide)).trans hs1_19),
          (hregU .x20 (by decide)).trans ((hs5_kept .x20 (by decide) (by decide) (by decide) (by decide)).trans hs1_20),
          (hregU .x21 (by decide)).trans ((hs5_kept .x21 (by decide) (by decide) (by decide) (by decide)).trans hs1_21),
          (hregU .x26 (by decide)).trans ((hs5_kept .x26 (by decide) (by decide) (by decide) (by decide)).trans hs1_26),
          (hregU .x27 (by decide)).trans ((hs5_kept .x27 (by decide) (by decide) (by decide) (by decide)).trans hs1_27),
          htailU, huPay, Nat.mod_lt _ (htCarryP_pos l), fun _ => hpresibU⟩))).conseq
      (by unfold PRE_SIB_STEPS; omega) ?_
    rintro u res c ⟨c0, ⟨s4, pRes, c1, c2, ⟨_, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
      ⟨hst2, hcy2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩, _, rfl⟩, _, rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; unfold PRE_SIB_STEPS; omega,
           by simp only [ExecCost.add]; unfold PRE_SIB_CYCLES; omega,
           h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  · -- `l = 3`: read `T_3[0][leaf ^^^ 1]` directly (`0` queries)
    have hl_eq : l = 3 := by omega
    have hmg : htMerged l = false := by unfold htMerged; simp [hl3]
    rw [if_neg (by simp [hmg])]
    have hpc1 : s1.pc = 0x13cc#64 := by
      subst hl_eq; simp only [s1, SymState.toState_pc, tSymPre1.res, E.eval, BinOp.eval, CmpOp.eval, hx3]; decide
    have hlf512 : leaf < 512 := by subst hl_eq; exact hlf_lt
    have hxor : leaf ^^^ 1 < 2 ^ (9 - 0) := Nat.xor_lt_two_pow (n := 9) hlf512 (by decide)
    have hslot : ((BitVec.ofNat 64 leaf ^^^ 1#64) <<< 5) + 0x20000#64 = t3Slot 0 (leaf ^^^ 1) := by
      rw [bv_xor_one leaf hlf4, bv_ofNat_shl, show (0x20000#64 : Word) = BitVec.ofNat 64 0x20000 from rfl, bv_ofNat_add]
      apply BitVec.eq_of_toNat_eq; unfold t3Slot ADDR_T3; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hslot8 : ((BitVec.ofNat 64 leaf ^^^ 1#64) <<< 5) + 131080#64 = t3Slot 0 (leaf ^^^ 1) + 8#64 := by
      rw [← hslot]; bv_omega
    have hoblL3 : tSymPreL3.res.obligs s1 := by
      simp only [Result.obligs, tSymPreL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_20, sh5, BitVec.add_zero]
      rw [hslot, hslot8]
      have hv0 : accessValid (t3Slot 0 (leaf ^^^ 1)) 8 = true :=
        accessValid_of_nat _ 8 (by have := t3Slot_toNat 0 (leaf ^^^ 1) 0 (by decide) hxor (by decide); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this; unfold MEMORY_BYTES; omega)
          (by have := t3Slot_toNat 0 (leaf ^^^ 1) 0 (by decide) hxor (by decide); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this; omega)
      have hv8 : accessValid (t3Slot 0 (leaf ^^^ 1) + 8#64) 8 = true :=
        accessValid_of_nat _ 8 (by have := t3Slot_toNat 0 (leaf ^^^ 1) 8 (by decide) hxor (by decide); unfold MEMORY_BYTES; omega)
          (by have := t3Slot_toNat 0 (leaf ^^^ 1) 8 (by decide) hxor (by decide); omega)
      exact ⟨hv8, hv0⟩
    have hstL3 := symRun_reloc tSymPreL3 tIndepPreL3 tcPreL3 s1 hpc1 hoblL3
    set s2 := tSymPreL3.res.st.toState s1 (tSymPreL3.res.pc.eval s1 + (0x13cc#64 - 0x1000#64))
    have hreg2 : RegsPreserved [.x6, .x7, .x14, .x15] s1 s2 := SymState.regsPreserved tPresPreL3 s1 _
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil tMemNilPreL3 s1 _ a).trans (hmem1 a)
    have hpc2 : s2.pc = 0x13e4#64 := by simp only [s2, SymState.toState_pc, tSymPreL3.res, E.eval]; decide
    obtain ⟨ht0, ht8, _⟩ := hstat.t3 0 (by decide) (leaf ^^^ 1) hxor
    have hs2_14 : s2.getReg .x14 = nodeLo0 (t3 0 (leaf ^^^ 1)) := by
      simp only [s2, SymState.toState_getReg, tSymPreL3.res, RegFile.get, E.eval, BinOp.eval, hs1_20, sh5, BitVec.add_zero]
      rw [hslot, hmem1]; exact ht0
    have hs2_15 : s2.getReg .x15 = nodeLo1 (t3 0 (leaf ^^^ 1)) := by
      simp only [s2, SymState.toState_getReg, tSymPreL3.res, RegFile.get, E.eval, BinOp.eval, hs1_20, sh5]
      rw [hslot8, hmem1]; exact ht8
    have hht2 : HtParamsTableAt s2 := by intro l' hl'; have := hstat.ht l' hl'; simpa only [hmem2] using this
    obtain ⟨u, hstU, hpcU, hregU, hmemU, hu8, hu9, htailU, huPay⟩ :=
      hmod_tail s2 (t3 0 (leaf ^^^ 1)) (hstat.t3m.lt_two_pow (by decide) hxor) hpc2
        ((hreg2 .x3 (by decide)).trans hs1_3) hs2_14 hs2_15
        ((hreg2 .x18 (by decide)).trans hs1_18) ((hreg2 .x20 (by decide)).trans hs1_20)
        hht2 (BuildTree.ChildAt.of_eq hch hmem2)
    have hstAll : Steps signImage s (16 + 6 + (5 + 1 + DIVMOD128_STEPS + 27))
        (16 + 6 + (5 + 1 + DIVMOD128_CYCLES + 27)) u :=
      Steps.of_eq ((hst1.trans hstL3).trans hstU) rfl rfl
    refine (SimRun.of_steps_val (0#256, (t3 0 (leaf ^^^ 1)).toNat % htCarryP l) hstAll).conseq
      (by unfold PRE_SIB_STEPS; omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    have hreg02 : RegsPreserved preSibClob s s2 := hreg1.trans hreg2 (by decide) (by decide)
    refine ⟨show 16 + 6 + (5 + 1 + DIVMOD128_STEPS + 27) ≤ PRE_SIB_STEPS by decide,
      show 16 + 6 + (5 + 1 + DIVMOD128_CYCLES + 27) ≤ PRE_SIB_CYCLES by decide,
      hpcU, hreg02.trans hregU (fun _ h => h) (by decide),
      fun a ha => (hmemU a (fun r hr => by simp at hr; rcases hr with rfl|rfl; (have := ha (0x1000, 0x11c0) (by simp [preSibMem]); omega); (have := ha (0x51000, 0x51028) (by simp [preSibMem]); omega))).trans (hmem2 a),
      hu8, hu9,
      (hregU .x18 (by decide)).trans ((hreg2 .x18 (by decide)).trans hs1_18),
      (hregU .x19 (by decide)).trans ((hreg2 .x19 (by decide)).trans hs1_19),
      (hregU .x20 (by decide)).trans ((hreg2 .x20 (by decide)).trans hs1_20),
      (hregU .x21 (by decide)).trans ((hreg2 .x21 (by decide)).trans hs1_21),
      (hregU .x26 (by decide)).trans ((hreg2 .x26 (by decide)).trans hs1_26),
      (hregU .x27 (by decide)).trans ((hreg2 .x27 (by decide)).trans hs1_27),
      htailU, huPay, Nat.mod_lt _ (htCarryP_pos l), fun h => absurd h hl3⟩

/-! ### 5. One `H_wots` trial (`sign_hwots_loop` → `bnez a0`) -/

def hwClobT : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwMem : List (Nat × Nat) :=
  [(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1318), (DATA_LO - 112, DATA_LO)]

theorem HbufTail.of_memEq {s t : MachineState} {tree : Nat} {cur : Node × Node} (h : HbufTail s tree cur)
    (hm : MemEqOutside hwMem s t) : HbufTail t tree cur := by
  have k : ∀ a : Word, 0x1008 ≤ a.toNat → a.toNat < 0x1200 → t.getMem a = s.getMem a := by
    intro a h1 h2
    apply hm a
    intro r hr
    simp only [hwMem, DATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨(k _ (by decide) (by decide)).trans h1, (k _ (by decide) (by decide)).trans h2,
    (k _ (by decide) (by decide)).trans h3, (k _ (by decide) (by decide)).trans h4,
    (k _ (by decide) (by decide)).trans h5, (k _ (by decide) (by decide)).trans h6,
    (k _ (by decide) (by decide)).trans h7⟩

theorem staticFree_hwMem : ∀ r ∈ hwMem, StaticFree r := by
  intro r hr; simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> (simp only [StaticFree, DATA_LO]; omega)

theorem hwTrial (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (l tree leaf ctr targetPay : Nat)
    (cur : Node × Node) (hl : l < 4) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) (htgt : targetPay < htCarryP l)
    (s : MachineState) (hpc : s.pc = 0x1468#64) (hstat : SignStatic sk msg t3 s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr)
    (hx9 : s.getReg .x9 = hwBase l leaf cur) (htail : HbufTail s tree cur)
    (hpay : s.getMem 0x51020#64 = BitVec.ofNat 64 targetPay) :
    SimRun signImage s (hQuery (wireHWots l tree leaf ctr cur.1 cur.2)) 7515
      (fun t ans c =>
        RegsPreserved hwClobT s t ∧ MemEqOutside hwMem s t ∧
        (∀ v, decodeHWotsFor l targetPay ans = some v →
          c.steps ≤ 7515 ∧ c.cycles ≤ 7515 + ORACLE_QUERY_RISCV_CYCLES ∧
          t.pc = 0x14b0#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
          ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
        (decodeHWotsFor l targetPay ans = none →
          c.steps ≤ 61 ∧ c.cycles ≤ 88 + ORACLE_QUERY_RISCV_CYCLES ∧ t.pc = 0x14a4#64)) := by
  have hst1 := symRun_reloc tSymW tIndepW tcW s hpc trivial
  set s1 := tSymW.res.st.toState s (tSymW.res.pc.eval s + (0x1468#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x148c#64 := by simp only [s1, SymState.toState_pc, tSymW.res, E.eval]; decide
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
    simp [s1, tSymW.res, memEval, Addr.eval, E.eval, BinOp.eval]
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
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 4136#64 by decide, hmt _ (by decide),
        htail.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 4144#64 by decide, hmt _ (by decide),
        htail.2.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 4152#64 by decide, hmt _ (by decide),
        htail.2.2.2.2.2.2]; rfl
  have hPreHash := SimRun.steps_then hst1 (SimRun.of_hash hfE hs1_x5 hvalid hquery)
  rw [show tSymW.res.steps = 9 from rfl, show tSymW.res.cycles = 9 from rfl] at hPreHash
  refine (SignHMsg.SimRun.then_steps_var (M := 7505) hPreHash ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  set s2 := writeHash s1 ans
  have hpc2 : s2.pc = 0x1490#64 := by rw [writeHash_pc, hpc1]; decide
  have hw := writeHash_getMem_words s1 ans
  rw [hs1_x12] at hw
  -- `mv a0, gp; lui t1, 0x51; ld a1, 32(t1)`
  have hst3 := symRun_reloc tSymMv tIndepMv tcMv s2 hpc2 trivial
  set s3 := tSymMv.res.st.toState s2 (tSymMv.res.pc.eval s2 + (0x1490#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x149c#64 := by simp only [s3, SymState.toState_pc, tSymMv.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x6, .x10, .x11] s2 s3 := SymState.regsPreserved tPresMv s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tMemNilMv s2 _
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 l := by
    simp [s3, tSymMv.res, RegFile.get, E.eval, s2, hregs1 .x3 (by decide), hx3]
  have hs2_pay : s2.getMem 0x51020#64 = BitVec.ofNat 64 targetPay := by
    rw [writeHash_getMem_ne s1 ans 0x51020#64
      (by rw [hs1_x12]; decide) (by rw [hs1_x12]; decide) (by rw [hs1_x12]; decide) (by rw [hs1_x12]; decide),
      hmt _ (by decide), hpay]
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 targetPay := by
    simp [s3, tSymMv.res, RegFile.get, E.eval, hs2_pay]
  -- `call decode_wots`
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x14a0#64).setPC AutoLayout.SG_PC_decode_wots) :=
    Steps.of_jal_ra_code tcCdw 0 0x718000ef#32 _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x14a0#64).setPC AutoLayout.SG_PC_decode_wots
  have hs4m : ∀ a, s4.getMem a = s2.getMem a := fun a => by
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  have hm24 : MemEqOutside [(0x1000, 0x1008), (0x1200, 0x1220)] s s4 := by
    intro a ha
    have h0 := ha (0x1000, 0x1008) (by simp)
    have h1 := ha (0x1200, 0x1220) (by simp)
    rw [hs4m, writeHash_getMem_ne s1 ans a
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
      hmem1 a (fun r hr => by simp at hr; subst hr; exact h0)]
  have hs4_x2 : s4.getReg .x2 = s.getReg .x2 := by
    rw [hs4r .x2 (by decide), hregs3 .x2 (by decide)]
    simp only [s2, writeHash_getReg]; exact hregs1 .x2 (by decide)
  have hstat4 : SignStatic sk msg t3 s4 :=
    hstat.of_memEqOutside hs4_x2 hm24
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, DATA_LO])
  have hsp4 : s4.getReg .x2 = WOTS_DP_BASE := hs4_x2.trans hstat.sp
  have hpc_uh : AutoLayout.SG_PC_decode_wots + BitVec.ofNat 64 (4 * 181) = AutoLayout.SG_PC_dw_unrank_half := by decide
  obtain ⟨n5, c5, t5, hst5, hn5, hc5, hpc5, hres5, hregs5⟩ :=
    decodeWotsSign_spec AutoLayout.codeAt_SG_decode_wots (hpc_uh ▸ AutoLayout.codeAt_SG_dw_unrank_half)
      l hl targetPay (lt_trans htgt (lt_trans (htCarryP_lt32 l hl) (by decide))) ans s4 rfl
      ((hs4r .x10 (by decide)).trans hs3_x10) ((hs4r .x11 (by decide)).trans hs3_x11)
      (by rw [hsp4]; decide) (by rw [hsp4]; decide) (by rw [hsp4]; decide)
      hstat4.ht hstat4.wdp ((hs4m _).trans hw.1) ((hs4m _).trans hw.2.1) ((hs4m _).trans hw.2.2.1)
  have hpc5' : t5.pc = 0x14a0#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- `bnez a0, sign_hwots_ok`
  have hst6 := symRun_reloc tSymBr tIndepBr tcBr t5 hpc5' trivial
  set t6 := tSymBr.res.st.toState t5 (tSymBr.res.pc.eval t5 + (0x14a0#64 - 0x1000#64))
  have hregs6 : RegsPreserved [] t5 t6 := SymState.regsPreserved tPresBr t5 _
  have hmem6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil tMemNilBr t5 _
  have hmem5 : MemEqOutside (dwMem WOTS_DP_BASE) s4 t5 := by
    cases hdw : decodeHWotsFor l targetPay ans with
    | none => rw [hdw] at hres5; exact fun a _ => hres5.2.1 a
    | some v => rw [hdw] at hres5; rw [← hsp4]; exact hres5.2.2.2.2
  refine ⟨3 + 1 + n5 + 1, 3 + 1 + c5 + 1, t6, by omega,
    Steps.of_eq (hst3.trans (hj4.trans (hst5.trans hst6)))
      (by rw [show tSymMv.res.steps = 3 from rfl, show tSymBr.res.steps = 1 from rfl]; omega)
      (by rw [show tSymMv.res.cycles = 3 from rfl, show tSymBr.res.cycles = 1 from rfl]; omega), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s3 :=
      (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans hregs3
        (fun _ h => h) (by decide)
    have r2 : RegsPreserved [.x1] s3 s4 :=
      (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have r12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s4 := r1.trans r2 (by decide) (by decide)
    have r5 : RegsPreserved hwClobT s t5 := r12.trans hregs5 (by decide) (by decide)
    exact r5.trans hregs6 (fun _ h => h) (by simp)
  · intro a ha
    rw [hmem6, hmem5 a (fun r hr => by
      simp [dwMem, WOTS_DP_BASE, DATA_LO] at hr
      rcases hr with rfl | rfl
      · exact ha (0x1300, 0x1318) (by simp [hwMem])
      · exact ha (DATA_LO - 112, DATA_LO) (by simp [hwMem, DATA_LO])),
      hm24 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [hwMem]))]
  · intro v hv
    rw [hv] at hres5
    obtain ⟨h10, h11, _, hdig, _⟩ := hres5
    refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, blocks_wireHWots]; omega,
      ?_, by rw [hregs6 .x11 (by simp)]; exact h11, fun i hi => ?_⟩
    · simp only [t6, SymState.toState_pc, tSymBr.res, E.eval, CmpOp.eval, h10]; decide
    · rw [getByte_of_getMem (hmem6 _)]; exact hdig i hi
  · intro hv
    rw [hv] at hres5
    obtain ⟨h10, _, hn5_rej, hc5_rej⟩ := hres5
    refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, blocks_wireHWots]; omega, ?_⟩
    simp only [t6, SymState.toState_pc, tSymBr.res, E.eval, CmpOp.eval, h10]; decide

/-! ### 6. The counter search `sign_hwots_loop` against `searchLoop` -/

/-- Tight `SimRun.bind` where the continuation's step budget depends on the oracle answer `a`
    (so accept/reject branches don't add worst-case bounds from both branches). -/
private theorem simRun_bind_tight {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m : Nat} {m₂ : α → Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁) (hm : m₁ ≤ m)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      c₁.steps + m₂ a ≤ m ∧ SimRun image t (ideal₂ a) (m₂ a) (P₂ t a c₁)) :
    SimRun image s (ideal₁ >>= ideal₂) m
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ a ∧ c = c₁.add c₂) := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro t a c₁ hp₁ hst₁
  obtain ⟨hbd, hrun₂⟩ := h₂ t a c₁ hp₁ hst₁
  apply hrun₂ (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro u b c₂ hp₂ hst₂
  have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g tailBlks tailCalls hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

theorem hwSearch (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (l tree leaf targetPay : Nat)
    (cur : Node × Node) (hl : l < 4) (hlf : leaf < 4096) (htgt : targetPay < htCarryP l) :
    ∀ (fuel ctr : Nat) (s : MachineState), 1 ≤ fuel → ctr + fuel = htMaxCtr l →
      s.pc = 0x1468#64 → SignStatic sk msg t3 s → s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr → s.getReg .x9 = hwBase l leaf cur →
      s.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) → HbufTail s tree cur →
      s.getMem 0x51020#64 = BitVec.ofNat 64 targetPay →
      SimRun signImage s (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsFor l targetPay) fuel ctr)
        (64 * fuel + 7500)
        (fun t res c =>
          c.steps ≤ 64 * fuel + 7500 ∧ c.cycles ≤ (91 + ORACLE_QUERY_RISCV_CYCLES) * fuel + 7500 ∧
          RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
          match res with
          | none => t.pc = 0x2b6c#64
          | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x14b0#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
              ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) := by
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hstat hx3 hx8 hx9 hx21 htail hpay
    have hctr : ctr < htMaxCtr l := by omega
    have hT := hwTrial sk msg t3 l tree leaf ctr targetPay cur hl hlf (by omega) htgt s hpc hstat hx3 hx8 hx9 htail hpay
    rw [searchLoop_succ']
    -- First specialize `hT` so the step bound is conditioned on accept vs reject
    refine (simRun_bind_tight hT (m := 64 * (fuel' + 1) + 7500)
      (m₂ := fun ans => if (decodeHWotsFor l targetPay ans).isSome then 0 else 3 + 64 * fuel' + 7500)
      (by omega)
      (P₂ := fun _ ans c₁ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        (c₁.add c).steps ≤ 64 * (fuel' + 1) + 7500 ∧
        (c₁.add c).cycles ≤ (91 + ORACLE_QUERY_RISCV_CYCLES) * (fuel' + 1) + 7500 ∧
        RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
        match res with
        | none => t.pc = 0x2b6c#64
        | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x14b0#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
            ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i)
      (fun t ans c₁ hP _ => ?_)).conseq le_rfl ?_
    · obtain ⟨hregsT, hmemT, hfound, hnone⟩ := hP
      have htx8 : t.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregsT .x8 (by decide), hx8]
      have hregsT' : RegsPreserved hwClob s t := hregsT.mono (by decide)
      cases hdw : decodeHWotsFor l targetPay ans with
      | some v =>
        obtain ⟨hs1, hc1, hpcT, hx11T, hdigT⟩ := hfound v hdw
        simp only [hdw, Option.isSome_some, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        refine (SimRun.of_steps_val (some (ctr, v)) (Steps.refl t)).conseq le_rfl ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp only [ExecCost.add]; omega,
          by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega,
          hregsT', hmemT, hctr, hpcT, htx8, hx11T, decodeHWotsFor_valid hdw, hdigT⟩
      | none =>
        obtain ⟨hs1, hc1, hpcT⟩ := hnone hdw
        simp only [hdw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, ?_⟩
        have hst1 := symRun_reloc tSymNx tIndepNx tcNx t hpcT trivial
        set t1 := tSymNx.res.st.toState t (tSymNx.res.pc.eval t + (0x14a4#64 - 0x1000#64))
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
          have hpc1 : t1.pc = 0x14ac#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            decide
          have hstJ := symRun_reloc tSymJ tIndepJ tcJ t1 hpc1 trivial
          set t2 := tSymJ.res.st.toState t1 (tSymJ.res.pc.eval t1 + (0x14ac#64 - 0x1000#64))
          have hpc2 : t2.pc = 0x2b6c#64 := by simp only [t2, SymState.toState_pc, tSymJ.res, E.eval]; decide
          refine (SimRun.of_steps_val none (hst1.trans hstJ)).conseq (by simp [tSymNx.res, tSymJ.res]) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by simp only [ExecCost.add, tSymNx.res, tSymJ.res]; omega,
            by simp only [ExecCost.add, tSymNx.res, tSymJ.res]; omega,
            hregs_s1.trans (SymState.regsPreserved tPresJ t1 _) (fun _ h => h) (by simp),
            fun a ha => (SymState.memEq_of_nil tMemNilJ t1 _ a).trans (hmem_s1 a ha), hpc2⟩
        | succ f'' =>
          have hlt : ctr + 1 < htMaxCtr l := by omega
          have hpc1 : t1.pc = 0x1468#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hlt, decide_true, ↓reduceIte]
            decide
          have hstat1 : SignStatic sk msg t3 t1 :=
            hstat.of_memEqOutside (hregs_s1 .x2 (by decide)) hmem_s1 staticFree_hwMem
          have hpay1 : t1.getMem 0x51020#64 = BitVec.ofNat 64 targetPay :=
            (hmem_s1 _ (by intro r hr; simp [hwMem, DATA_LO] at hr; rcases hr with rfl|rfl|rfl|rfl <;> (first | right; decide | left; decide))).trans hpay
          have hrec := ih (ctr + 1) t1 (by omega) (by omega) hpc1 hstat1
            (by rw [hregs_s1 .x3 (by decide), hx3]) ht1x8 (by rw [hregs_s1 .x9 (by decide), hx9])
            (by rw [hregs_s1 .x21 (by decide), hx21]) (htail.of_memEq hmem_s1) hpay1
          refine (SimRun.steps_then hst1 hrec).conseq (by rw [show tSymNx.res.steps = 2 from rfl]; omega) ?_
          rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
          refine ⟨by simp only [ExecCost.add, tSymNx.res]; omega,
            by simp only [ExecCost.add, tSymNx.res]; rw [Nat.mul_succ]; omega,
            hregs_s1.trans hregs' (fun _ h => h) (fun _ h => h), hmem_s1.trans hmem', hm'⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, _, _, ⟨hs, hc, hregs, hmem, hm⟩, _, rfl⟩ _
      exact ⟨hs, hc, hregs, hmem, hm⟩

/-! ### 7. `sign_hwots_ok` and loop tail -/

/-- The `CTRS` cells written by `sign_hwots_ok` (`CTRS[1 + l]` and `CTRS[6]`). -/
def okMem (l : Nat) : List (Nat × Nat) := [(0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388)]

theorem ctrs48_ne (l : Nat) (hl : l < 4) : (4992#64 : Word) ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

theorem staticFree_okMem (l : Nat) (hl : l < 4) : ∀ r ∈ okMem l, StaticFree r := by
  intro r hr
  simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> (simp only [StaticFree, DATA_LO]; omega)

/-- `sign_hwots_ok` (`w[300..309)`): store `CTRS[6]` and `CTRS[1 + l]`, branch on `l == 3`. -/
theorem hwOkStore (l ctr sI : Nat) (hl : l < 4) (s : MachineState)
    (hpc : s.pc = 0x14b0#64) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 sI) :
    ∃ s1, Steps signImage s 9 9 s1 ∧
      s1.pc = (if l < 3 then 0x14d4#64 else 0x14f8#64) ∧
      RegsPreserved [.x5, .x6] s s1 ∧ MemEqOutside (okMem l) s s1 ∧
      s1.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      s1.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr := by
  have hobl : tSymOk1.res.obligs s := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx3]; decide)
  have hst1 := symRun_reloc tSymOk1 tIndepOk1 tcOk1 s hpc hobl
  set s1 := tSymOk1.res.st.toState s (tSymOk1.res.pc.eval s + (0x14b0#64 - 0x1000#64))
  have haddr : ((s.getReg .x3 + 1#64) <<< 3 + 4944#64) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    rw [hx3]; exact ctrs_addr l hl
  have hmA : s1.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      ↓reduceIte, hx8]
  have hmB : s1.getMem 4992#64 = BitVec.ofNat 64 sI := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      ctrs48_ne l hl, ↓reduceIte, hx11]
  have hmem1 : MemEqOutside (okMem l) s s1 := by
    intro a ha
    have h0 := ha (0x1358 + 8 * l, 0x1360 + 8 * l) (by simp [okMem])
    have h1 := ha (0x1380, 0x1388) (by simp [okMem])
    have hne1 : a ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
      intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    have hne2 : a ≠ 4992#64 := by intro heq; rw [heq] at h1; simp at h1
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      hne1, hne2, ↓reduceIte]
  refine ⟨s1, hst1, ?_, SymState.regsPreserved tPresOk1 s _, hmem1,
    by rw [show ADDR_CTRS + 48#64 = 4992#64 by decide]; exact hmB, hmA⟩
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (simp only [s1, SymState.toState_pc, tSymOk1.res, E.eval, BinOp.eval, CmpOp.eval, hx3]; decide)

/-- Loop tail (`w[320..324)`): `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`. -/
theorem htTail (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = 0x1500#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if l + 1 < 4 then 0x1360#64 else 0x1510#64) ∧
      v.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧ v.getReg .x4 = u.getReg .x18 ∧
      RegsPreserved [.x3, .x4, .x5] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc tSymPost tIndepPost tcPost u hpc trivial
  refine ⟨_, hst, ?_, ?_, by simp [tSymPost.res, RegFile.get, E.eval], SymState.regsPreserved tPresPost u _,
    SymState.memEq_of_nil tMemNilPost u _⟩
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [SymState.toState_pc, tSymPost.res, E.eval, BinOp.eval, CmpOp.eval, hx3]; decide)
  · simp [tSymPost.res, RegFile.get, E.eval, BinOp.eval, hx3, bv_ofNat_add]

/-! ### 8. Layer facts, frames, list helpers -/

theorem ht_cfg (l : Nat) (hl : l < 4) :
    1 ≤ htHeight l ∧ htHeight l ≤ 10 ∧ 2 ≤ htL l ∧ htL l ≤ 24 ∧ 48 ≤ htOthBase l ∧ 3 ≤ htAuthBase l ∧
    8 + l < 13 + htOthBase l ∧ 13 + htOthBase l + htL l - 1 ≤ 141 + htAuthBase l ∧
    141 + htAuthBase l + htHeight l ≤ N_NARR ∧
    htOthBase l + (htL l - 1) = htOthBase (l + 1) ∧ htAuthBase l + htHeight l = htAuthBase (l + 1) ∧
    htBitOffset l + htHeight l = htBitOffset (l + 1) ∧ htOthBase (l + 1) ≤ 128 ∧ htAuthBase (l + 1) ≤ 40 ∧
    2 ^ htHeight l ≤ 1024 := by
  interval_cases l <;> decide

theorem leaf_pres (pos l : Nat) (hl : l < 4) (hpos : pos < POS_LIMIT) :
    (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l < htN l := by
  unfold POS_LIMIT HT_INST at hpos
  interval_cases l <;> simp only [htBitOffset, htHeight, htN] <;> omega

def narrRng (i j : Nat) : Nat × Nat := (0x3000 + 32 * i, 0x3000 + 32 * j + 24)

/-- Footprint of one layer's `ht_build_tree` / `compute_l3_signed_leaf` call. -/
def treeMem (l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2980), (0x2a00, 0x2a80),
   (DATA_LO - 48, DATA_LO), narrRng (8 + l) (8 + l), narrRng (13 + htOthBase l) (13 + htOthBase l + htL l - 2),
   narrRng (141 + htAuthBase l) (141 + htAuthBase l + htHeight l - 1)]

/-- Footprint of one whole layer. -/
def layerMem (l : Nat) : List (Nat × Nat) := preSibMem ++ hwMem ++ okMem l ++ treeMem l

theorem treeMem_gap (l a : Nat) (h1 : 0x1220 ≤ a) (h2 : a < 0x1600) :
    ∀ r ∈ treeMem l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  simp only [treeMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [DATA_LO]; omega)

theorem hbtFrame_memEq {l leaf sI : Nat} (hl : l < 4) (hsI : sI < htL l) {u t : MachineState}
    (hsp : u.getReg .x2 = WOTS_DP_BASE)
    (h : BuildTree.HbtMemFrame (u.getReg .x2) (BuildTree.hbtWritten (some leaf) l (13 + htOthBase l)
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
    simp only [BuildTree.htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · rw [show WOTS_DP_BASE.toNat = DATA_LO from rfl]; exact ha _ (by simp [treeMem])

/-- Memory equality outside `rs` for every non-padding word (i.e. all addresses outside `[0x3000, 0x46a0)`,
    plus the 3 active words `offset ∈ {0, 8, 16}` of every `NARR` slot). -/
def MemEqOutsideHt (rs : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, (∀ r ∈ rs, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
    (0x3000 ≤ a.toNat ∧ a.toNat < 0x46a0 →
      (a.toNat - 0x3000) % 32 = 0 ∨ (a.toNat - 0x3000) % 32 = 8 ∨ (a.toNat - 0x3000) % 32 = 16) →
    t.getMem a = s.getMem a

theorem MemEqOutsideHt.of_memEqOutside {rs : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside rs s t) : MemEqOutsideHt rs s t := fun a ha _ => h a ha

theorem MemEqOutsideHt.trans {rs : List (Nat × Nat)} {s u t : MachineState}
    (h1 : MemEqOutsideHt rs s u) (h2 : MemEqOutsideHt rs u t) : MemEqOutsideHt rs s t :=
  fun a ha hp => (h2 a ha hp).trans (h1 a ha hp)

theorem MemEqOutsideHt.sub {rs1 rs2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutsideHt rs1 s t) (hsub : ∀ x ∈ rs1, ∃ y ∈ rs2, y.1 ≤ x.1 ∧ x.2 ≤ y.2) :
    MemEqOutsideHt rs2 s t := fun a ha hp => h a (fun x hx => by
  obtain ⟨y, hy, h1, h2⟩ := hsub x hx; have := ha y hy; omega) hp

theorem MemEqOutsideHt.to_memEqOutside_narr {rs : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutsideHt rs s t) : MemEqOutside ((0x3000, 0x46a0) :: rs) s t := fun a ha =>
  h a (fun r hr => ha r (List.mem_cons_of_mem _ hr)) (fun hN => by have := ha (0x3000, 0x46a0) (by simp); omega)

theorem staticFree_narrFull : StaticFree (0x3000, 0x46a0) := by
  simp only [StaticFree, DATA_LO]; omega

theorem narrAt_keep_ht {rs : List (Nat × Nat)} {s t : MachineState} {j : Nat} {nd : Node}
    (hj : j < N_NARR) (hm : MemEqOutsideHt rs s t)
    (hdisj : ∀ r ∈ rs, r.2 ≤ 0x3000 + 32 * j ∨ 0x3000 + 32 * j + 24 ≤ r.1) (h : NarrAt s j nd) :
    NarrAt t j nd := by
  have key : ∀ k, k = 0 ∨ k = 8 ∨ k = 16 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk => by
    have hk32 : k < 32 := by rcases hk with rfl | rfl | rfl <;> decide
    have htn := Base.narrW_toNat hj hk32
    apply hm (narrW j k)
    · intro r hr; have := hdisj r hr; rw [htn]; rcases hk with rfl | rfl | rfl <;> omega
    · intro _; rw [htn]; rcases hk with rfl | rfl | rfl <;> omega
  exact ⟨(key 0 (Or.inl rfl)).trans h.1, (key 8 (Or.inr (Or.inl rfl))).trans h.2.1,
    (key 16 (Or.inr (Or.inr rfl))).trans h.2.2⟩

theorem cl3Frame_memEq {sI : Nat} (hsI : sI < 22) {u t : MachineState}
    (hsp : u.getReg .x2 = WOTS_DP_BASE)
    (hmem : MemEqOutside (cl3Mem (u.getReg .x2)) u t)
    (hslot : NarrSlotEqExcept (fun j => (172 ≤ j ∧ j < 181) ∨ (∃ ci < 22, j = chainIdxNat 3 120 sI ci)) u t) :
    MemEqOutsideHt (treeMem 3) u t := by
  intro a ha hp
  by_cases hN : 0x3000 ≤ a.toNat ∧ a.toNat < 0x46a0
  · set j := (a.toNat - 0x3000) / 32
    set off := (a.toNat - 0x3000) % 32
    have hj : j < N_NARR := by unfold N_NARR; omega
    have hwo := hp hN
    have hnot : ¬ ((172 ≤ j ∧ j < 181) ∨ (∃ ci < 22, j = chainIdxNat 3 120 sI ci)) := by
      have h1 := ha (narrRng (8 + 3) (8 + 3)) (by simp [treeMem])
      have h2 := ha (narrRng (13 + htOthBase 3) (13 + htOthBase 3 + htL 3 - 2)) (by simp [treeMem])
      have h3 := ha (narrRng (141 + htAuthBase 3) (141 + htAuthBase 3 + htHeight 3 - 1)) (by simp [treeMem])
      simp only [narrRng, htOthBase, htAuthBase, htL, htHeight] at h1 h2 h3
      rintro (⟨h172, h181⟩ | ⟨ci, hci, hjci⟩)
      · omega
      · unfold chainIdxNat at hjci; split_ifs at hjci <;> omega
    have hjeq := hslot j hj hnot
    have ha_eq : ∀ k, k < 32 → off = k → a = narrW j k := fun k hk hok => by
      apply BitVec.eq_of_toNat_eq; rw [Base.narrW_toNat hj hk]; omega
    rcases hwo with h0 | h8 | h16
    · rw [ha_eq 0 (by decide) h0]; exact hjeq.1
    · rw [ha_eq 8 (by decide) h8]; exact hjeq.2.1
    · rw [ha_eq 16 (by decide) h16]; exact hjeq.2.2
  · apply hmem a
    intro r hr
    rw [hsp] at hr
    simp only [cl3Mem, WOTS_DP_BASE, DATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have := ha (0x1000, 0x11c0) (by simp [treeMem]); omega
    · exact ha (0x1200, 0x1220) (by simp [treeMem])
    · have := ha (0x2a00, 0x2a80) (by simp [treeMem]); omega
    · omega
    · exact ha (DATA_LO - 48, DATA_LO) (by simp [treeMem, DATA_LO])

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

theorem getD_app_left' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

theorem digits_toNat (i : Nat) (hi : i < 24) : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
  simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 9. The layer tree / L3 leaf call (`0x14d4`/`0x14f8` → `0x1500`) -/

/-- Postcondition at `sht_layer_done` (`0x1500`). -/
def TreePost (l _leaf sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node)
    (c : ExecCost) : Prop :=
  t.pc = 0x1500#64 ∧ (l < 3 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  (∀ ci < htL l, NarrAt t (chainIdxNat l (13 + htOthBase l) sI ci) (r.2.2.getD ci 0)) ∧
  (∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (r.2.1.getD h 0)) ∧
  RegsPreserved (BuildTree.htBuildTreeClob ++ cl3Clob ++ [.x8, .x9, .x21]) u t ∧
  MemEqOutsideHt (treeMem l) u t ∧
  c.steps ≤ 10 + BuildTree.htBuildTreeMaxSteps (htHeight l) ∧
  c.cycles ≤ 10 + BuildTree.htBuildTreeMaxCycles (htHeight l)

theorem htTree (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (l tree leaf sI : Nat)
    (v : WotsDigits) (sibAns : BitVec 256)
    (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hv : wotsValid l v) (u : MachineState)
    (hpc : u.pc = if l < 3 then 0x14d4#64 else 0x14f8#64)
    (hstat : SignStatic sk msg t3 u) (hx3 : u.getReg .x3 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf)
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i)
    (hps : l < 3 → BuildTree.PreSibAt u (merkleNodeOf sibAns))
    (htree3 : l = 3 → tree = 0) :
    SimRun signImage u (htLayerSignCarryM (skSeedOf sk) t3 l tree leaf (htVf v) sibAns)
      (10 + BuildTree.htBuildTreeMaxSteps (htHeight l))
      (fun t r c => TreePost l leaf sI u t r c) := by
  obtain ⟨hh1, hh2, _, _, _, _, hob, hab, habN, _⟩ := ht_cfg l hl
  have hsp := hstat.sp
  have hsI' : sI < htL l := hsI ▸ step1Idx_lt l v
  have hsp_al : (u.getReg .x2).toNat % 8 = 0 := by rw [hsp]; decide
  have hsp_hi : (u.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [hsp]; decide
  by_cases hm : l < 3
  · rw [if_pos hm] at hpc
    have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    unfold htLayerSignCarryM; rw [if_pos hmg]
    obtain ⟨_, _, _, _, mOB, mAB, _⟩ := htp_mem u l hl hstat.ht
    have hobl2 : tSymOk2.res.obligs u := by
      simp only [Result.obligs, tSymOk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, sh7]
      exact ⟨htp_valid l 104 hl (by omega) (by omega), htp_valid l 72 hl (by omega) (by omega)⟩
    have hst2 := symRun_reloc tSymOk2 tIndepOk2 tcOk2 u hpc hobl2
    set s1 := tSymOk2.res.st.toState u (tSymOk2.res.pc.eval u + (0x14d4#64 - 0x1000#64))
    have hpc1 : s1.pc = 0x14f0#64 := by simp only [s1, SymState.toState_pc, tSymOk2.res, E.eval]; decide
    have hregs1 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] u s1 := SymState.regsPreserved tPresOk2 u _
    have hmem1 : ∀ a, s1.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilOk2 u _
    have hj := Steps.of_jal_ra_code (s := s1) tcCbt 0 0x75d000ef#32 _ rfl rfl 0x14f4#64
      AutoLayout.SG_PC_ht_build_tree rfl (by decide) (by rw [hpc1]; rfl)
    set s2 := (s1.setReg .x1 0x14f4#64).setPC AutoLayout.SG_PC_ht_build_tree
    have hs2m : ∀ a, s2.getMem a = u.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2r : ∀ r, r ≠ .x1 → s2.getReg r = s1.getReg r := fun r hr => by
      simp only [s2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr)
    have hsp2 : s2.getReg .x2 = WOTS_DP_BASE := by rw [hs2r .x2 (by decide), hregs1 .x2 (by decide), hsp]
    have hN : s2.getMem (BuildTree.htNAddr l) = BitVec.ofNat 64 (htN l) := by
      rw [hs2m]; have h := hstat.ht l hl; simp only at h
      rw [← BuildTree.htNAddr_eq_table l hl]; exact h.2.2.2.2.2.2.2.2.2.2.1
    have hvf : ∀ ci < htL l, htVf v ci ≤ htW l - 1 ∧
        (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci := fun ci hci =>
      ⟨htVf_le hv ci hci, by rw [getByte_of_getMem (hs2m _), hdig ci hci]; rfl⟩
    have hps2 : BuildTree.PreSibAt s2 (merkleNodeOf sibAns) := by
      have hp := hps hm; exact ⟨(hs2m _).trans hp.1, (hs2m _).trans hp.2.1, (hs2m _).trans hp.2.2⟩
    have hbt := BuildTree.htBuildTreePre_spec BuildTree.htBuildTreeLayout_sign BuildTree.codeAt_SG_hbtPreSib rfl
      (skSeedOf sk) l tree (13 + htOthBase l) (141 + htAuthBase l) sI leaf (htVf v) sibAns
      hm hleaf hpres s2 rfl
      (by rw [hsp2]; decide) (by rw [hsp2]; decide) (by rw [hsp2]; decide)
      (by rw [hs2r .x8 (by decide)]; simp only [s1, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mAB])
      (by rw [hs2r .x9 (by decide)]; simp [s1, tSymOk2.res, RegFile.get, E.eval, hx3])
      ((hs2r .x18 (by decide)).trans ((hregs1 .x18 (by decide)).trans hx18))
      ((hs2r .x19 (by decide)).trans ((hregs1 .x19 (by decide)).trans hx19))
      ((hs2r .x20 (by decide)).trans ((hregs1 .x20 (by decide)).trans hx20))
      (by rw [hs2r .x21 (by decide)]; simp only [s1, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mOB])
      ((hs2r .x26 (by decide)).trans ((hregs1 .x26 (by decide)).trans hx26))
      ((hs2r .x27 (by decide)).trans ((hregs1 .x27 (by decide)).trans hx27))
      ((hs2m _).trans hstat.seed.1) ((hs2m _).trans hstat.seed.2) hN hps2
      ⟨hsI', hob, hab, habN, (hs2m _).trans hctr, hvf⟩
    have hst02 : Steps signImage u 8 8 s2 := Steps.of_eq (hst2.trans hj) rfl rfl
    refine (SimRun.steps_then hst02
      (SimRun.then_steps (k := 1) (cyc := 1)
        (f := fun s3 => tSymJDone.res.st.toState s3 (tSymJDone.res.pc.eval s3 + (0x14f4#64 - 0x1000#64)))
        hbt (fun s3 _ _ ⟨⟨hpc3_raw, _⟩, _, _⟩ _ => by
          have hpc3 : s3.pc = 0x14f4#64 := by
            rw [hpc3_raw]; simp only [s2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
          exact Steps.of_eq (symRun_reloc tSymJDone tIndepJDone tcJDone s3 hpc3 trivial) rfl rfl))).conseq
      (by omega) ?_
    rintro t r c ⟨c0, ⟨s3, c1, ⟨⟨hpc3_raw, hch3, _, hregs3, hframe3, htgt3⟩, hcs3, hcy3⟩, _, ht_eq, rfl⟩, _, rfl⟩ _
    obtain ⟨hl1, hl2, hn1, hn2⟩ := htgt3 leaf rfl
    have hmemJ : ∀ a, t.getMem a = s3.getMem a := fun a => by rw [ht_eq]; exact SymState.memEq_of_nil tMemNilJDone s3 _ a
    have hregJ : RegsPreserved [] s3 t := by rw [ht_eq]; exact SymState.regsPreserved tPresJDone s3 _
    have hreg02 : RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] u s2 :=
      hregs1.trans ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
        (by decide) (by decide)
    refine ⟨by rw [ht_eq]; simp only [SymState.toState_pc, tSymJDone.res, E.eval]; decide,
      fun _ => BuildTree.ChildAt.of_eq hch3 hmemJ, hl1, hl2,
      fun ci hci => narrAt_of_eq hmemJ (hn1 ci hci),
      fun h hh => narrAt_of_eq hmemJ (hn2 h hh),
      (hreg02.trans hregs3 (by decide) (by decide)).trans hregJ (fun _ h => h) (by simp),
      fun a ha _ => (hmemJ a).trans ((hbtFrame_memEq hl hsI' hsp2 hframe3 a ha).trans (hs2m a)),
      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  · -- `l = 3`: `mv a0, s4; call compute_l3_signed_leaf`
    rw [if_neg hm] at hpc
    have hl3 : l = 3 := by omega
    have hmg : htMerged l = false := by unfold htMerged; simp [hm]
    unfold htLayerSignCarryM; rw [if_neg (by simp [hmg])]
    subst hl3
    have htr0 : tree = 0 := htree3 rfl
    subst htr0
    have hstPre := symRun_reloc tSymL3Pre tIndepL3Pre tcL3Pre u hpc trivial
    set s1 := tSymL3Pre.res.st.toState u (tSymL3Pre.res.pc.eval u + (0x14f8#64 - 0x1000#64))
    have hpc1 : s1.pc = 0x14fc#64 := by simp only [s1, SymState.toState_pc, tSymL3Pre.res, E.eval]; decide
    have hreg1 : RegsPreserved [.x10] u s1 := SymState.regsPreserved tPresL3Pre u _
    have hmem1 : ∀ a, s1.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilL3Pre u _
    have hj := Steps.of_jal_ra_code (s := s1) tcCl3 0 0x4ed010ef#32 _ rfl rfl 0x1500#64
      AutoLayout.SG_PC_compute_l3_signed_leaf rfl (by decide) (by rw [hpc1]; rfl)
    set s2 := (s1.setReg .x1 0x1500#64).setPC AutoLayout.SG_PC_compute_l3_signed_leaf
    have hs2m : ∀ a, s2.getMem a = u.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2r : ∀ r, r ≠ .x1 → s2.getReg r = s1.getReg r := fun r hr => by
      simp only [s2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 r _ (Ne.symm hr)
    have hsp2 : s2.getReg .x2 = WOTS_DP_BASE := by rw [hs2r .x2 (by decide), hreg1 .x2 (by decide), hsp]
    have hvbuf2 : ∀ i < 22, s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 (htVf v i) := fun i hi => by
      have hd := hdig i hi
      rw [getByte_of_getMem (hs2m _)]
      apply BitVec.eq_of_toNat_eq
      rw [hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (htVf_le hv i hi) (by decide))]; rfl
    have hcl3 := computeL3SignedLeaf_spec (skSeedOf sk) t3 leaf sI (htVf v)
      (by simpa [htHeight] using hleaf) hsI' (fun i hi => htVf_le hv i hi) s2 rfl
      (by rw [hsp2]; decide) (by rw [hsp2]; decide) (by rw [hsp2]; decide)
      (by rw [hs2r .x10 (by decide)]; simp [s1, tSymL3Pre.res, RegFile.get, E.eval, hx20])
      ((hs2m _).trans hstat.seed.1) ((hs2m _).trans hstat.seed.2)
      (fun d hd i hi => by have := hstat.t3 d hd i hi; exact ⟨(hs2m _).trans this.1, (hs2m _).trans this.2.1, (hs2m _).trans this.2.2⟩)
      hvbuf2 ((hs2m _).trans hctr)
    have hst02 : Steps signImage u 2 2 s2 := Steps.of_eq (hstPre.trans hj) rfl rfl
    have hms_ge : 28000 ≤ BuildTree.htBuildTreeMaxSteps (htHeight 3) := by decide
    have hmc_ge : 150000 ≤ BuildTree.htBuildTreeMaxCycles (htHeight 3) := by decide
    refine (SimRun.steps_then hst02
      (SimRun.bind (m₂ := 0)
        (P₂ := fun t0 sv _ t r c => t = t0 ∧ r = ((0, 0), l3AuthPathOf t3 leaf, sv) ∧ c = ⟨0, 0, 0, 0⟩)
        hcl3 (fun t0 sv _ _ _ =>
          (SimRun.of_steps_val ((0, 0), l3AuthPathOf t3 leaf, sv) (Steps.refl t0)).conseq le_rfl (fun _ _ _ h _ => h)))).conseq
      (by omega) ?_
    rintro t r c ⟨c0, ⟨t0, sv, c1, c2, ⟨htpc_raw, hsvLen, hauth, hch, hslot, hregC, hmemC, hcsC, hcyC⟩, _,
      ⟨ht_eq, hr_eq, hc2_eq⟩, _, hc12⟩, _, hcc⟩ _
    subst ht_eq hr_eq hc2_eq hc12 hcc
    have htpc : t.pc = 0x1500#64 := by
      rw [htpc_raw]; simp only [s2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
    have hreg02 : RegsPreserved [.x1, .x10] u s2 :=
      hreg1.trans ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
        (by decide) (by decide)
    have hauthLen : (l3AuthPathOf t3 leaf).length = htHeight 3 := by simp [l3AuthPathOf]
    refine ⟨htpc, fun h => absurd h hm, hauthLen, hsvLen,
      fun ci hci => by simpa [htOthBase] using hch ci hci,
      fun h hh => by simpa [htAuthBase] using hauth h hh,
      hreg02.trans hregC (by decide) (by decide),
      fun a ha hp => (cl3Frame_memEq hsI' hsp2 hmemC hslot a ha hp).trans (hs2m a),
      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### 10. One layer -/

def LAYER_STEPS (l : Nat) : Nat :=
  PRE_SIB_STEPS + (64 * htMaxCtr l + 7500) + 9 + (10 + BuildTree.htBuildTreeMaxSteps (htHeight l)) + 4
def LAYER_CYCLES (l : Nat) : Nat :=
  PRE_SIB_CYCLES + ((91 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l + 7500) + 9 +
    (10 + BuildTree.htBuildTreeMaxCycles (htHeight l)) + 4

/-- Registers the HT phase may change (`sp`, `s6..s9` are kept). -/
def htClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x26, .x27, .x28, .x29, .x30, .x31]

/-- What an accepted layer leaves behind (state after the loop tail). -/
def LayerOk (l remPos ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (t : MachineState) : Prop :=
  t.pc = (if l + 1 < 4 then 0x1360#64 else 0x1510#64) ∧ t.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧
  t.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧ (l + 1 < 4 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  ctr < htMaxCtr l ∧ t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  NarrAt t (8 + l) (r.2.2.getD (step1Idx l v) 0) ∧
  (∀ j < htL l - 1, NarrAt t (13 + htOthBase l + j) ((removeAt (step1Idx l v) r.2.2).getD j 0)) ∧
  (∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (r.2.1.getD h 0))

theorem memEq_layer {l : Nat} {r : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r s t)
    (hsub : ∀ x ∈ r, x ∈ layerMem l) : MemEqOutsideHt (layerMem l) s t :=
  MemEqOutsideHt.of_memEqOutside (BgsOwnerBase.memEq_sub h fun x hx => ⟨x, hsub x hx, le_rfl, le_rfl⟩)

theorem memEqHt_layer {l : Nat} {r : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutsideHt r s t)
    (hsub : ∀ x ∈ r, x ∈ layerMem l) : MemEqOutsideHt (layerMem l) s t :=
  h.sub fun x hx => ⟨x, hsub x hx, le_rfl, le_rfl⟩

theorem htLayer (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (pos l remPos : Nat)
    (cur : Node × Node) (hl : l < 4) (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l)
    (s : MachineState) (hpc : s.pc = 0x1360#64) (hstat : SignStatic sk msg t3 s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (htLayerM (skSeedOf sk) t3 l remPos cur) (LAYER_STEPS l)
      (fun t o c => c.steps ≤ LAYER_STEPS l ∧ c.cycles ≤ LAYER_CYCLES l ∧
        RegsPreserved htClob s t ∧ MemEqOutsideHt (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2b6c#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpow⟩ := ht_cfg l hl
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have hleaf : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  have hP0 := htPreSib sk msg t3 l remPos cur hl hrp37 hleaf s hpc hstat hx3 hx4 hch
  unfold htLayerM
  dsimp only
  refine (SimRun.bind hP0 (m₂ := (64 * htMaxCtr l + 7500) + 9 + (10 + BuildTree.htBuildTreeMaxSteps (htHeight l)) + 4)
    (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
      (c : ExecCost) =>
      c.steps ≤ (64 * htMaxCtr l + 7500) + 9 + (10 + BuildTree.htBuildTreeMaxSteps (htHeight l)) + 4 ∧
      c.cycles ≤ ((91 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l + 7500) + 9 +
        (10 + BuildTree.htBuildTreeMaxCycles (htHeight l)) + 4 ∧
      RegsPreserved htClob s t ∧ MemEqOutsideHt (layerMem l) s t ∧
      match o with
      | none => t.pc = 0x2b6c#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun u1 pre _ ⟨_, _, hpc1, hregs1, hmem1, h1x8, h1x9, h1x18, h1x19, h1x20, h1x21, h1x26, h1x27, htail1,
      hpay1, htgt1, hps1⟩ _ => by
    have hstat1 : SignStatic sk msg t3 u1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1 staticFree_preSibMem
    have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
    have h1x4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hregs1 .x4 (by decide)).trans hx4
    have hS := hwSearch sk msg t3 l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) pre.2 cur hl (by omega) htgt1
      (htMaxCtr l) 0 u1 (htMaxCtr_pos l) (by omega) hpc1 hstat1 h1x3 h1x8 h1x9 h1x21 htail1 hpay1
    refine (SimRun.bind hS (m₂ := 9 + (10 + BuildTree.htBuildTreeMaxSteps (htHeight l)) + 4)
      (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
        (c : ExecCost) =>
        c.steps ≤ 9 + (10 + BuildTree.htBuildTreeMaxSteps (htHeight l)) + 4 ∧
        c.cycles ≤ 9 + (10 + BuildTree.htBuildTreeMaxCycles (htHeight l)) + 4 ∧
        RegsPreserved htClob s t ∧ MemEqOutsideHt (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2b6c#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t)
      (fun t found _ ⟨_, _, hregsT, hmemT, hm⟩ _ => by
      have hregs_sT : RegsPreserved htClob s t := hregs1.trans hregsT (by decide) (by decide)
      have hmem_sT : MemEqOutsideHt (layerMem l) s t :=
        (memEq_layer hmem1 (by intro x hx; simp [layerMem, hx])).trans
          (memEq_layer hmemT (by intro x hx; simp [layerMem, hx]))
      have htx3 : t.getReg .x3 = BitVec.ofNat 64 l := (hregsT .x3 (by decide)).trans h1x3
      rcases found with _ | ⟨ctr, v⟩
      · refine (SimRun.of_steps_val none (Steps.refl t)).conseq (by omega) ?_
        rintro u o c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregs_sT, hmem_sT, hm, htx3, (hregsT .x4 (by decide)).trans h1x4⟩
      · obtain ⟨hctr, hpcT, htx8, htx11, hv, hdig⟩ := hm
        have hstatT : SignStatic sk msg t3 t :=
          hstat1.of_memEqOutside (hregsT .x2 (by decide)) hmemT staticFree_hwMem
        obtain ⟨u2, hst2, hpc2, hregs2, hmem2, hu2c48, hu2ctr⟩ :=
          hwOkStore l ctr (step1Idx l v) hl t hpcT htx3 htx8 htx11
        have hstat2 : SignStatic sk msg t3 u2 :=
          hstatT.of_memEqOutside (hregs2 .x2 (by decide)) hmem2 (staticFree_okMem l hl)
        have hk : ∀ rg, rg ∉ hwClob → rg ∉ [Reg.x5, .x6] → u2.getReg rg = u1.getReg rg :=
          fun rg h1 h2 => (hregs2 rg h2).trans (hregsT rg h1)
        have hdig2 : ∀ i < htL l, (u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i := by
          intro i hi
          have hi24 : i < 24 := lt_of_lt_of_le hi (Codebook.htL_le_24 l)
          rw [getByte_of_getMem (hmem2 _ ?_)]
          · exact hdig i hi
          · intro r hr
            simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rw [alignToDword_toNat, digits_toNat i hi24]
            rcases hr with rfl | rfl <;> (dsimp only; omega)
        have hps2 : l < 3 → BuildTree.PreSibAt u2 (merkleNodeOf pre.1) := fun hl3 => by
          have hp := hps1 hl3
          have hmem12 : ∀ a : Word, 0x51000 ≤ a.toNat → a.toNat < 0x51018 → u2.getMem a = u1.getMem a := fun a h1 h2 => by
            rw [hmem2 a (fun r hr => by simp [okMem] at hr; rcases hr with rfl|rfl <;> omega),
                hmemT a (fun r hr => by simp [hwMem, DATA_LO] at hr; rcases hr with rfl|rfl|rfl|rfl <;> omega)]
          exact ⟨(hmem12 _ (by decide) (by decide)).trans hp.1,
                 (hmem12 _ (by decide) (by decide)).trans hp.2.1,
                 (hmem12 _ (by decide) (by decide)).trans hp.2.2⟩
        have hT := htTree sk msg t3 l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (step1Idx l v) v pre.1
          hl hleaf hpres rfl hv u2 hpc2 hstat2 ((hregs2 .x3 (by decide)).trans htx3)
          ((hk .x18 (by decide) (by decide)).trans h1x18)
          ((hk .x19 (by decide) (by decide)).trans h1x19)
          ((hk .x20 (by decide) (by decide)).trans h1x20)
          ((hk .x26 (by decide) (by decide)).trans h1x26)
          ((hk .x27 (by decide) (by decide)).trans h1x27)
          hu2c48 hdig2 hps2
          (fun hl3 => by subst hl3; rw [hrp]; unfold POS_LIMIT HT_INST at hpos; simp only [htBitOffset, htHeight]; omega)
        refine (SimRun.steps_then hst2 (SimRun.bind hT (m₂ := 4)
          (P₂ := fun t3s r _ (t4 : MachineState)
            (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
            c = ⟨4, 4, 0, 0⟩ ∧ o = some (ctr, v, r) ∧ LayerOk l remPos ctr v r t4 ∧
            RegsPreserved [.x3, .x4, .x5] t3s t4 ∧ (∀ a, t4.getMem a = t3s.getMem a))
          (fun t3s r _ hP3 _ => ?_))).conseq (by omega) ?_
        · obtain ⟨hpc3, hch3, hl1, hl2, hn1, hn2, hregs3, hmem3, _, _⟩ := hP3
          have hx3_3 : t3s.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), htx3]
          obtain ⟨t4, hst4, hpc4, hx3_4, hx4_4, hregs4, hmem4⟩ := htTail l hl t3s hpc3 hx3_3
          refine (SimRun.of_steps_val (some (ctr, v, r)) hst4).conseq le_rfl ?_
          rintro t' o' c' ⟨rfl, rfl, rfl⟩ _
          have hsI := step1Idx_lt l v
          refine ⟨rfl, rfl, ⟨hpc4, hx3_4, ?_, fun h => BuildTree.ChildAt.of_eq (hch3 (by omega)) hmem4, hctr, ?_, hl1,
            hl2, ?_, ?_, fun h hh => narrAt_of_eq hmem4 (hn2 h hh)⟩, hregs4, hmem4⟩
          · rw [hx4_4, hregs3 .x18 (by decide), hk .x18 (by decide) (by decide), h1x18]
          · rw [hmem4, hmem3 _ ?_ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hu2ctr]
            rw [bv_ofNat_toNat_of_lt (by omega)]
            exact treeMem_gap l _ (by omega) (by omega)
          · have h := hn1 (step1Idx l v) hsI
            unfold chainIdxNat at h
            rw [if_pos rfl] at h
            exact narrAt_of_eq hmem4 h
          · intro j hj
            exact narrAt_of_eq hmem4 (narr_removeAt hl2 hsI hn1 j hj)
        · rintro t4 o c ⟨c', ⟨t3s, r, c3, c4, ⟨_, _, _, _, _, _, hregs3, hmem3, hcs3, hcc3⟩, _,
            ⟨rfl, rfl, hok, hregs4, hmem4⟩, _, rfl⟩, _, rfl⟩ _
          refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, ?_, ?_, hok⟩
          · have r23 : RegsPreserved htClob t t3s := hregs2.trans hregs3 (by decide) (by decide)
            exact (hregs_sT.trans r23 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (by decide)
          · intro a ha hp
            rw [hmem4, memEqHt_layer hmem3 (by intro x hx; simp [layerMem, hx]) a ha hp,
              memEq_layer hmem2 (by intro x hx; simp [layerMem, hx]) a ha hp, hmem_sT a ha hp])).conseq (by omega)
      (fun t o c ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, hc12⟩ _ =>
        ⟨by rw [hc12]; simp only [ExecCost.add]; omega,
         by rw [hc12]; simp only [ExecCost.add]; omega, hregs, hmem, hm⟩))).conseq
    (by unfold LAYER_STEPS; omega) ?_
  rintro t o c ⟨u1, pre, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, rfl⟩ _
  refine ⟨by simp only [ExecCost.add]; unfold LAYER_STEPS; omega,
    by simp only [ExecCost.add]; unfold LAYER_CYCLES; omega, hregs, hmem, hm⟩

/-! ### 11. The layer loop -/

/-- Everything the HT phase may write: scratch, `DIGITS`, `CTRS[1..6]`, `0x51000..0x51028`,
    stack frames below `DATA_LO`, and the HT `NARR` slots `8..11`, `61..140`, `144..180`. -/
def htMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1388), (0x1600, 0x1740), (0x2800, 0x2980),
   (0x2a00, 0x2a80), (0x51000, 0x51028), (DATA_LO - 112, DATA_LO), narrRng 8 11, narrRng 61 140, narrRng 144 180]

theorem staticFree_htMem : ∀ r ∈ htMem, StaticFree r := by
  intro r hr
  simp only [htMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [StaticFree, DATA_LO]; omega)

theorem layerMem_sub (l : Nat) (hl : l < 4) : ∀ x ∈ layerMem l, ∃ y ∈ htMem, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  interval_cases l <;> decide

theorem layerMem_disj (l : Nat) (hl : l < 4) (k : Nat)
    (hk : k < 8 + l ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) :
    ∀ r ∈ layerMem l, r.2 ≤ 0x3000 + 32 * k ∨ 0x3000 + 32 * k + 24 ≤ r.1 := by
  obtain ⟨hh1, _, hL2, _, hob48, hab3, _, _, habN, hstepO, hstepA, _, hob128, hab40, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  intro r hr
  simp only [layerMem, preSibMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl)) | (rfl|rfl)) | (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    (simp only [DATA_LO]; omega)

theorem layerMem_ctrs (l j : Nat) (hl : l < 4) (hj : j < 4) (hjl : j ≠ l) :
    ∀ r ∈ layerMem l, 0x1350 + 8 * (1 + j) < r.1 ∨ r.2 ≤ 0x1350 + 8 * (1 + j) := by
  intro r hr
  simp only [layerMem, preSibMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl)) | (rfl|rfl)) | (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    (simp only [DATA_LO]; omega)

/-- Loop invariant at `sign_ht_loop` (layer `l < 4`) or at `call pack_sig` (`l = 4`). -/
structure HtInv (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (pos l remPos : Nat)
    (cur : Node × Node) (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState) : Prop where
  pc : s.pc = if l < 4 then 0x1360#64 else 0x1510#64
  st : SignStatic sk msg t3 s
  gp : s.getReg .x3 = BitVec.ofNat 64 l
  tp : s.getReg .x4 = BitVec.ofNat 64 remPos
  rp : remPos = pos / 2 ^ htBitOffset l
  child : l < 4 → BuildTree.ChildAt s cur.1 cur.2
  len1 : s1s.length = l
  len2 : oths.length = htOthBase l - 48
  len3 : auths.length = htAuthBase l - 3
  len4 : ctrs.length = l
  n1 : ∀ j < l, NarrAt s (8 + j) (s1s.getD j 0)
  n2 : ∀ j < htOthBase l - 48, NarrAt s (61 + j) (oths.getD j 0)
  n3 : ∀ j < htAuthBase l - 3, NarrAt s (144 + j) (auths.getD j 0)
  c : ∀ j < l, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) = BitVec.ofNat 64 (ctrs.reverse.getD j 0) ∧
    ctrs.reverse.getD j 0 < htMaxCtr j

theorem HtInv.step {sk : SecretKey} {msg : Message} {t3 : Nat → Nat → Node} {pos l remPos : Nat}
    {cur : Node × Node} {s1s oths auths : List Node} {ctrs : List Nat} {s t : MachineState}
    (hl : l < 4) (ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (hinv : HtInv sk msg t3 pos l remPos cur s1s oths auths ctrs s) (hstat : SignStatic sk msg t3 t)
    (hmem : MemEqOutsideHt (layerMem l) s t) (hok : LayerOk l remPos ctr v r t) :
    HtInv sk msg t3 pos (l + 1) (remPos / 2 ^ htHeight l) r.1 (s1s ++ [r.2.2.getD (step1Idx l v) 0])
      (oths ++ removeAt (step1Idx l v) r.2.2) (auths ++ r.2.1) (ctr :: ctrs) t := by
  obtain ⟨hpcT, hx3T, hx4T, hchT, hctrT, hctrsT, hl1, hl2, hn8, hnO, hnA⟩ := hok
  obtain ⟨hh1, _, hL2, _, hob48, hab3, _, _, habN, hstepO, hstepA, hstepB, _, _, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  have hsI := step1Idx_lt l v
  have hrlen : (removeAt (step1Idx l v) r.2.2).length = htL l - 1 := by
    rw [length_removeAt _ _ (by omega), hl2]
  have keep : ∀ k nd, (k < 8 + l ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) →
      NarrAt s k nd → NarrAt t k nd := fun k nd hk h =>
    narrAt_keep_ht (by unfold N_NARR; omega) hmem (layerMem_disj l hl k hk) h
  refine ⟨hpcT, hstat, hx3T, hx4T, ?_, hchT, by simp [hinv.len1], ?_, ?_, by simp [hinv.len4], ?_, ?_, ?_, ?_⟩
  · rw [hinv.rp, Nat.div_div_eq_div_mul, ← Nat.pow_add, hstepB]
  · rw [List.length_append, hinv.len2, hrlen]; omega
  · rw [List.length_append, hinv.len3, hl1]; omega
  · intro j hj
    by_cases hjl : j < l
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len1]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n1 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len1]; omega), hinv.len1, show j - l = 0 by omega,
        show j = l by omega]
      exact hn8
  · intro j hj
    by_cases hjl : j < htOthBase l - 48
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len2]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n2 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len2]; omega), hinv.len2]
      have h := hnO (j - (htOthBase l - 48)) (by omega)
      rwa [show 13 + htOthBase l + (j - (htOthBase l - 48)) = 61 + j by omega] at h
  · intro j hj
    by_cases hjl : j < htAuthBase l - 3
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len3]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n3 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len3]; omega), hinv.len3]
      have h := hnA (j - (htAuthBase l - 3)) (by omega)
      rwa [show 141 + htAuthBase l + (j - (htAuthBase l - 3)) = 144 + j by omega] at h
  · intro j hj
    have hrl : ctrs.reverse.length = l := by rw [List.length_reverse, hinv.len4]
    rw [List.reverse_cons]
    by_cases hjl : j < l
    · rw [getD_app_left' _ _ _ _ (by rw [hrl]; exact hjl)]
      obtain ⟨hm, hlt⟩ := hinv.c j hjl
      refine ⟨?_, hlt⟩
      rw [← hm]
      apply hmem
      · have := layerMem_ctrs l j hl (by omega) (by omega)
        rw [bv_ofNat_toNat_of_lt (by omega)]
        exact this
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [getD_app_right' _ _ _ _ (by rw [hrl]; omega), hrl, show j - l = 0 by omega, show j = l by omega]
      exact ⟨hctrsT, hctrT⟩

/-- Outcome of the HT phase (relative to its entry state `s`). -/
def HtPost (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (pos : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) : Prop :=
  SignStatic sk msg t3 t ∧ MemEqOutsideHt htMem s t ∧ RegsPreserved htClob s t ∧
  match res with
  | Sum.inl l => t.pc = AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
      t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x1510#64 ∧
      s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4 ∧
      (∀ l < 4, NarrAt t (8 + l) (s1s.getD l 0)) ∧ (∀ j < 80, NarrAt t (61 + j) (oths.getD j 0)) ∧
      (∀ j < 37, NarrAt t (144 + j) (auths.getD j 0)) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctrs.getD l 0) ∧
        ctrs.getD l 0 < htMaxCtr l)

def htStepsRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_STEPS (D_LAYERS - (rem + 1)) + htStepsRem rem

def htCyclesRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_CYCLES (D_LAYERS - (rem + 1)) + htCyclesRem rem

theorem htLoop (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (pos : Nat)
    (hpos : pos < POS_LIMIT) (s0 : MachineState) :
    ∀ (rem : Nat), rem ≤ D_LAYERS → ∀ (remPos : Nat) (cur : Node × Node) (s1s oths auths : List Node)
      (ctrs : List Nat) (s : MachineState),
      HtInv sk msg t3 pos (D_LAYERS - rem) remPos cur s1s oths auths ctrs s →
      MemEqOutsideHt htMem s0 s → RegsPreserved htClob s0 s →
      SimRun signImage s (signHtLoopE (skSeedOf sk) t3 rem remPos cur s1s oths auths ctrs) (htStepsRem rem)
        (fun t res c => HtPost sk msg t3 pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧ c.cycles ≤ htCyclesRem rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _ remPos cur s1s oths auths ctrs s hinv hmem hregs
    have h4 : D_LAYERS - 0 = 4 := rfl
    rw [h4] at hinv
    refine (SimRun.of_steps_val (Sum.inr (s1s, oths, auths, ctrs.reverse)) (Steps.refl s)).conseq le_rfl ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    have hpc := hinv.pc
    rw [if_neg (by decide)] at hpc
    refine ⟨⟨hinv.st, hmem, hregs, hpc, hinv.len1, ?_, ?_, by rw [List.length_reverse, hinv.len4], hinv.n1,
      fun j hj => hinv.n2 j (by decide +revert), fun j hj => hinv.n3 j (by decide +revert),
      fun l hl => hinv.c l hl⟩, by simp [htStepsRem], by simp [htCyclesRem]⟩
    · rw [hinv.len2]; rfl
    · rw [hinv.len3]; rfl
  | succ rem ih =>
    intro hrem remPos cur s1s oths auths ctrs s hinv hmem0 hregs0
    rw [signHtLoopE_succ]
    have hl : D_LAYERS - (rem + 1) < 4 := by unfold D_LAYERS; omega
    have hrem' : D_LAYERS - rem = D_LAYERS - (rem + 1) + 1 := by unfold D_LAYERS at hrem ⊢; omega
    have hpc : s.pc = 0x1360#64 := by rw [hinv.pc, if_pos hl]
    have hL := htLayer sk msg t3 pos (D_LAYERS - (rem + 1)) remPos cur hl hpos hinv.rp s hpc hinv.st hinv.gp hinv.tp
      (hinv.child hl)
    refine (SimRun.bind hL (m₂ := htStepsRem rem)
      (P₂ := fun _ _ _ t res c => HtPost sk msg t3 pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧
        c.cycles ≤ htCyclesRem rem)
      (fun t o _ hP _ => ?_)).conseq (by simp only [htStepsRem]; omega) ?_
    · obtain ⟨_, _, hregsL, hmemL, hm⟩ := hP
      have hmemH : MemEqOutsideHt htMem s t := hmemL.sub (layerMem_sub _ hl)
      have hmem0t : MemEqOutsideHt htMem s0 t := hmem0.trans hmemH
      have hregs0t : RegsPreserved htClob s0 t := hregs0.trans hregsL (fun _ h => h) (fun _ h => h)
      have hstatT : SignStatic sk msg t3 t :=
        hinv.st.of_memEqOutside (hregsL .x2 (by decide)) hmemH.to_memEqOutside_narr
          (fun r hr => by rcases List.mem_cons.mp hr with rfl | hr'; exact staticFree_narrFull; exact staticFree_htMem r hr')
      rcases o with _ | ⟨ctr, v, r⟩
      · refine (SimRun.of_steps_val (Sum.inl (D_LAYERS - (rem + 1))) (Steps.refl t)).conseq (by omega) ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        obtain ⟨hpcT, hx3T, hx4T⟩ := hm
        exact ⟨⟨hstatT, hmem0t, hregs0t, hpcT, hl, hx3T, by rw [hx4T, hinv.rp]; rfl⟩, by simp, by simp⟩
      · have hinv' := HtInv.step hl ctr v r hinv hstatT hmemL hm
        rw [← hrem'] at hinv'
        exact ih (by omega) _ _ _ _ _ _ t hinv' hmem0t hregs0t
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hpost, hcs2, hcc2⟩, _, rfl⟩ _
      refine ⟨hpost, by simp only [ExecCost.add, htStepsRem]; omega, by simp only [ExecCost.add, htCyclesRem]; omega⟩

/-! ### 12. The HT phase -/

/-- `CTRS[1 + l]` in the `TablesAndCtrs` spelling. -/
theorem ctrs_cell (l : Nat) : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l)) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]

def HT_STEPS : Nat := 1 + htStepsRem D_LAYERS
def HT_CYCLES : Nat := 1 + htCyclesRem D_LAYERS

/-- **HT phase of `_start`** (`signCode[215..324)`): from `li gp, 0` (`pc = 0x135c`, the end of the forest phase,
    `tp = pos`, the merged forest children `cur` in `CHILD`) the machine lockstep-simulates
    `signHtLoopE (skSeedOf sk) t3 4 pos cur [] [] [] []`. A failing layer `l` ends at `memo_reject` with `gp = l`,
    `tp = memoIdx l pos`; success ends at `call pack_sig` (`0x1510`) with the `4 + 80 + 37` HT nodes in `NARR` and the
    four HT counters in `CTRS[1..4]`. `SignStatic` is kept; memory changes only inside `htMem`, registers only
    inside `htClob`. -/
theorem ht_spec (sk : SecretKey) (msg : Message) (t3 : Nat → Nat → Node) (pos : Nat) (cur : Node × Node)
    (hpos : pos < POS_LIMIT) (s : MachineState) (hpc : s.pc = 0x135c#64) (hstat : SignStatic sk msg t3 s)
    (htp : s.getReg .x4 = BitVec.ofNat 64 pos) (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (signHtLoopE (skSeedOf sk) t3 D_LAYERS pos cur [] [] [] []) HT_STEPS
      (fun t res c => HtPost sk msg t3 pos s t res ∧ c.steps ≤ HT_STEPS ∧ c.cycles ≤ HT_CYCLES) := by
  have hst := symRun_reloc tSymLi tIndepLi tcLi s hpc trivial
  set s1 := tSymLi.res.st.toState s (tSymLi.res.pc.eval s + (0x135c#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved tPresLi s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilLi s _
  have hinv : HtInv sk msg t3 pos (D_LAYERS - D_LAYERS) pos cur [] [] [] [] s1 := by
    rw [show D_LAYERS - D_LAYERS = 0 from rfl]
    refine ⟨?_, hstat.of_memEqOutside (ranges := []) (hregs1 .x2 (by decide)) (fun a _ => hmem1 a) (by simp), ?_,
      (hregs1 .x4 (by decide)).trans htp, by simp [htBitOffset], fun _ => BuildTree.ChildAt.of_eq hch hmem1,
      rfl, rfl, rfl, rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by decide +revert),
      fun j hj => absurd hj (by decide +revert), fun j hj => absurd hj (by omega)⟩
    · simp only [s1, SymState.toState_pc, tSymLi.res, E.eval]; decide
    · simp [s1, tSymLi.res, RegFile.get, E.eval]
  have hL := htLoop sk msg t3 pos hpos s D_LAYERS le_rfl pos cur [] [] [] [] s1 hinv (fun a _ _ => hmem1 a)
    (hregs1.mono (by decide))
  refine (SimRun.steps_then hst hL).conseq (le_of_eq (by rw [show tSymLi.res.steps = 1 from rfl]; rfl)) ?_
  rintro t res c ⟨c', ⟨hpost, hcs, hcc⟩, _, rfl⟩ _
  have e1 : tSymLi.res.steps = 1 := rfl
  have e2 : tSymLi.res.cycles = 1 := rfl
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add, HT_STEPS, e1]; omega
  · simp only [ExecCost.add, HT_CYCLES, e2]; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignHt
