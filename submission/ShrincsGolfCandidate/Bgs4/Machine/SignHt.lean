import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSkip
import ShrincsGolfCandidate.Bgs4.Machine.CarryVer

/-!
# `S = 2,899 B` signer: the hypertree phase of `_start` (`SignHt.lean`)

`signCode[214..289)` (`0x1358..0x1484`):

- word `214` `li gp, 0`;
- `sign_ht_loop` (word `215`): `HT_PARAMS[gp]` (`s3 = h`, `s10 = L`, `s11 = w - 1`, `s5 = radix`), `s4 = leaf`,
  `s2 = tree`, `HBUF w1..w7 ← tree, lo128(CHILD[0]), lo128(CHILD[1]), 0, 0`, `s1 = w0` base, `s0 = 0`;
- `sign_hwots_loop` (word `254`): `w0 ← s1 | s0 << 24`, `ecall` (`H_wots`), `call decode_wots`, `bnez a0, ok`,
  `s0 += 1`, `blt s0, s5, loop`, `j memo_reject`;
- `sign_hwots_ok` (word `270`): `CTRS[6] ← step1Idx`, `CTRS[1 + gp] ← ctr`, `s5 = OB`, `s0 = AB`, `s1 = gp`,
  `call ht_build_tree`, `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`; falls through to `call pack_sig` (word `289`).

Main result: `ht_spec` (lockstep against `Scheme.signHtLoopE … 4 pos cur [] [] [] []`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.CarryVer
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slices and blocks -/

/-- `signCode[i, i + n)`. -/
def hb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block tSymLi := symRun {} (hb 214 1) 0x1000#64 4
shrincs_block tSymPre := symRun {} (hb 215 39) 0x1000#64 50
shrincs_block tSymW := symRun {} (hb 254 9) 0x1000#64 14
shrincs_block tSymMv := symRun {} (hb 264 1) 0x1000#64 4
shrincs_block tSymBr := symRun {} (hb 266 1) 0x1000#64 4
shrincs_block tSymNx := symRun {} (hb 267 2) 0x1000#64 6
shrincs_block tSymJ := symRun {} (hb 269 1) 0x1000#64 4
shrincs_block tSymOk1 := symRun {} (hb 270 7) 0x1000#64 10
shrincs_block tSymOk2 := symRun {} (hb 277 7) 0x1000#64 10
shrincs_block tSymPost := symRun {} (hb 285 1) 0x1000#64 4

-- carry stubs (appended words `1537..1597`) and the two `ht_build_tree` branches the one-leaf call runs through
shrincs_block tSymL0 := symRun {} (hb 1537 1) 0x1000#64 4
shrincs_block tSymSL := symRun {} (hb 1538 8) 0x1000#64 12
shrincs_block tSymSM := symRun {} (hb 1546 19) 0x1000#64 24
shrincs_block tSymLf1 := symRun {} (hb 1230 1) 0x1000#64 4
shrincs_block tSymLf2 := symRun {} (hb 1237 1) 0x1000#64 4
shrincs_block tSymCt := symRun {} (hb 1565 9) 0x1000#64 12
shrincs_block tSymT2 := symRun {} (hb 1574 1) 0x1000#64 4
shrincs_block tSymT3 := symRun {} (hb 1575 3) 0x1000#64 6
shrincs_block tSymT4 := symRun {} (hb 1578 1) 0x1000#64 4
shrincs_block tSymT5 := symRun {} (hb 1579 1) 0x1000#64 4
shrincs_block tSymC1 := symRun {} (hb 1580 13) 0x1000#64 16
shrincs_block tSymC2 := symRun {} (hb 1593 4) 0x1000#64 6
shrincs_block tSymC3 := symRun {} (hb 1597 1) 0x1000#64 4

theorem tIndepL0 : allPcIndep (hb 1537 1) = true := rfl
theorem tIndepSL : allPcIndep (hb 1538 8) = true := rfl
theorem tIndepSM : allPcIndep (hb 1546 19) = true := rfl
theorem tIndepLf1 : allPcIndep (hb 1230 1) = true := rfl
theorem tIndepLf2 : allPcIndep (hb 1237 1) = true := rfl
theorem tIndepCt : allPcIndep (hb 1565 9) = true := rfl
theorem tIndepT2 : allPcIndep (hb 1574 1) = true := rfl
theorem tIndepT3 : allPcIndep (hb 1575 3) = true := rfl
theorem tIndepT4 : allPcIndep (hb 1578 1) = true := rfl
theorem tIndepT5 : allPcIndep (hb 1579 1) = true := rfl
theorem tIndepC1 : allPcIndep (hb 1580 13) = true := rfl
theorem tIndepC2 : allPcIndep (hb 1593 4) = true := rfl
theorem tIndepC3 : allPcIndep (hb 1597 1) = true := rfl

theorem tPresL0 : regFilePreserved [.x3] tSymL0.res.st.regs = true := rfl
theorem tPresSL : regFilePreserved [.x1, .x2] tSymSL.res.st.regs = true := rfl
theorem tPresSM : regFilePreserved [.x5, .x6, .x9, .x17, .x18, .x19, .x20, .x22, .x26, .x27]
    tSymSM.res.st.regs = true := rfl
theorem tMemNilSM : tSymSM.res.st.mem = [] := rfl
theorem tPresLf1 : regFilePreserved [] tSymLf1.res.st.regs = true := rfl
theorem tPresLf2 : regFilePreserved [] tSymLf2.res.st.regs = true := rfl
theorem tPresCt : regFilePreserved [.x5, .x6] tSymCt.res.st.regs = true := rfl
theorem tPresT2 : regFilePreserved [] tSymT2.res.st.regs = true := rfl
theorem tPresT3 : regFilePreserved [.x5] tSymT3.res.st.regs = true := rfl
theorem tPresT4 : regFilePreserved [] tSymT4.res.st.regs = true := rfl
theorem tPresT5 : regFilePreserved [] tSymT5.res.st.regs = true := rfl
theorem tPresC1 : regFilePreserved [.x5, .x6, .x7, .x28] tSymC1.res.st.regs = true := rfl
theorem tPresC2 : regFilePreserved [.x3, .x4, .x5] tSymC2.res.st.regs = true := rfl
theorem tPresC3 : regFilePreserved [] tSymC3.res.st.regs = true := rfl

theorem tMemNilL0 : tSymL0.res.st.mem = [] := rfl
theorem tMemNilLf1 : tSymLf1.res.st.mem = [] := rfl
theorem tMemNilLf2 : tSymLf2.res.st.mem = [] := rfl
theorem tMemNilT2 : tSymT2.res.st.mem = [] := rfl
theorem tMemNilT3 : tSymT3.res.st.mem = [] := rfl
theorem tMemNilT4 : tSymT4.res.st.mem = [] := rfl
theorem tMemNilT5 : tSymT5.res.st.mem = [] := rfl
theorem tMemNilC2 : tSymC2.res.st.mem = [] := rfl
theorem tMemNilC3 : tSymC3.res.st.mem = [] := rfl

theorem tcL0 : CodeAt signImage 0x2804#64 (hb 1537 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcSM : CodeAt signImage 0x2828#64 (hb 1546 19) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcSL : CodeAt signImage 0x2808#64 (hb 1538 8) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcLf1 : CodeAt signImage 0x2338#64 (hb 1230 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcLf2 : CodeAt signImage 0x2354#64 (hb 1237 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCt : CodeAt signImage 0x2874#64 (hb 1565 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcT2 : CodeAt signImage 0x2898#64 (hb 1574 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcT3 : CodeAt signImage 0x289c#64 (hb 1575 3) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcT4 : CodeAt signImage 0x28a8#64 (hb 1578 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcT5 : CodeAt signImage 0x28ac#64 (hb 1579 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcC1 : CodeAt signImage 0x28b0#64 (hb 1580 13) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcC2 : CodeAt signImage 0x28e4#64 (hb 1593 4) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcC3 : CodeAt signImage 0x28f4#64 (hb 1597 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem tIndepLi : allPcIndep (hb 214 1) = true := rfl
theorem tIndepPre : allPcIndep (hb 215 39) = true := rfl
theorem tIndepW : allPcIndep (hb 254 9) = true := rfl
theorem tIndepMv : allPcIndep (hb 264 1) = true := rfl
theorem tIndepBr : allPcIndep (hb 266 1) = true := rfl
theorem tIndepNx : allPcIndep (hb 267 2) = true := rfl
theorem tIndepJ : allPcIndep (hb 269 1) = true := rfl
theorem tIndepOk1 : allPcIndep (hb 270 7) = true := rfl
theorem tIndepOk2 : allPcIndep (hb 277 7) = true := rfl
theorem tIndepPost : allPcIndep (hb 285 1) = true := rfl

theorem tPresLi : regFilePreserved [.x3] tSymLi.res.st.regs = true := rfl
theorem tPresPre : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27, .x28]
    tSymPre.res.st.regs = true := rfl
theorem tPresW : regFilePreserved [.x5, .x6, .x10, .x11, .x12] tSymW.res.st.regs = true := rfl
theorem tPresMv : regFilePreserved [.x10] tSymMv.res.st.regs = true := rfl
theorem tPresBr : regFilePreserved [] tSymBr.res.st.regs = true := rfl
theorem tPresNx : regFilePreserved [.x8] tSymNx.res.st.regs = true := rfl
theorem tPresJ : regFilePreserved [] tSymJ.res.st.regs = true := rfl
theorem tPresOk1 : regFilePreserved [.x5, .x6] tSymOk1.res.st.regs = true := rfl
theorem tPresOk2 : regFilePreserved [.x5, .x6, .x8, .x9, .x21] tSymOk2.res.st.regs = true := rfl
theorem tPresPost : regFilePreserved [] tSymPost.res.st.regs = true := rfl

theorem tMemNilLi : tSymLi.res.st.mem = [] := rfl
theorem tMemNilMv : tSymMv.res.st.mem = [] := rfl
theorem tMemNilBr : tSymBr.res.st.mem = [] := rfl
theorem tMemNilNx : tSymNx.res.st.mem = [] := rfl
theorem tMemNilJ : tSymJ.res.st.mem = [] := rfl
theorem tMemNilOk2 : tSymOk2.res.st.mem = [] := rfl
theorem tMemNilPost : tSymPost.res.st.mem = [] := rfl

theorem tcLi : CodeAt signImage 0x1358#64 (hb 214 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre : CodeAt signImage 0x135c#64 (hb 215 39) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcW : CodeAt signImage 0x13f8#64 (hb 254 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcEcall : CodeAt signImage 0x141c#64 (hb 263 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcMv : CodeAt signImage 0x1420#64 (hb 264 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCdw : CodeAt signImage 0x1424#64 (hb 265 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr : CodeAt signImage 0x1428#64 (hb 266 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcNx : CodeAt signImage 0x142c#64 (hb 267 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJ : CodeAt signImage 0x1434#64 (hb 269 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk1 : CodeAt signImage 0x1438#64 (hb 270 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk2 : CodeAt signImage 0x1454#64 (hb 277 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCbt : CodeAt signImage 0x1470#64 (hb 284 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPost : CodeAt signImage 0x1474#64 (hb 285 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_htLoop : AutoLayout.SG_PC_sign_ht_loop = 0x135c#64 := rfl
theorem pc_hwLoop : AutoLayout.SG_PC_sign_hwots_loop = 0x13f8#64 := rfl
theorem pc_hwOk : AutoLayout.SG_PC_sign_hwots_ok = 0x1438#64 := rfl
theorem pc_memoReject : AutoLayout.SG_PC_memo_reject = 0x2708#64 := rfl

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
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11368#64) = BitVec.ofNat 64 (141 + htAuthBase l) := by
  have h := ht l hl
  simp only at h
  obtain ⟨h0, h1, h2, _, _, _, _, _, h8, h9, _, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (11264#64 : Word) = BitVec.ofNat 64 (11264 + 0) from rfl, htp_addr l 0 hl (by omega),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0
  · rw [show (11272#64 : Word) = BitVec.ofNat 64 (11264 + 8) from rfl, htp_addr l 8 hl (by omega)]; exact h1
  · rw [show (11280#64 : Word) = BitVec.ofNat 64 (11264 + 16) from rfl, htp_addr l 16 hl (by omega)]; exact h2
  · rw [show (11328#64 : Word) = BitVec.ofNat 64 (11264 + 64) from rfl, htp_addr l 64 hl (by omega)]; exact h8
  · rw [show (11336#64 : Word) = BitVec.ofNat 64 (11264 + 72) from rfl, htp_addr l 72 hl (by omega)]; exact h9
  · rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, htp_addr l 104 hl (by omega)]; exact h11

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

theorem sibIdx_eq_xor (n : Nat) : sibIdx n = n ^^^ 1 := by
  unfold sibIdx
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [if_pos h, BuildTree.two_mul_xor_one]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [if_neg (by omega), BuildTree.two_mul_add_one_xor_one]; omega

theorem sib_pres (l n : Nat) (hl : l < 4) (h : n < htN l) : sibIdx n < htN l := by
  unfold sibIdx
  interval_cases l <;> simp only [htN] at h ⊢ <;> split <;> omega

/-- The shift the sign stubs compute (`5 - l + (l < 3)`) is `carryOff l`. -/
theorem sgOff (l : Nat) (hl : l < 4) :
    ((5#64 : Word) - BitVec.ofNat 64 l + (if BitVec.ult (BitVec.ofNat 64 l) 3#64 then 1#64 else 0#64)).toNat % 64 =
      (BitVec.ofNat 64 (carryOff l)).toNat % 64 := by
  interval_cases l <;> decide

theorem childAt_keep {ranges : List (Nat × Nat)} {s t : MachineState} {a b : Node}
    (h : BuildTree.ChildAt s a b) (hm : MemEqOutside ranges s t)
    (hr : ∀ r ∈ ranges, r.2 ≤ 0x2a40 ∨ 0x2a78 ≤ r.1) : BuildTree.ChildAt t a b := by
  have key : ∀ x : Word, 0x2a40 ≤ x.toNat → x.toNat < 0x2a78 → t.getMem x = s.getMem x :=
    fun x h1 h2 => hm x (fun r hrr => by have := hr r hrr; omega)
  exact ⟨(key _ (by decide) (by decide)).trans h.1, (key _ (by decide) (by decide)).trans h.2.1,
    (key _ (by decide) (by decide)).trans h.2.2.1, (key _ (by decide) (by decide)).trans h.2.2.2.1,
    (key _ (by decide) (by decide)).trans h.2.2.2.2.1, (key _ (by decide) (by decide)).trans h.2.2.2.2.2⟩

/-! ### 3. The ideal layer body -/

/-- One HT layer of `signHtLoopE` (sibling leaf, counter search for its carried bits, then the layer tree),
    without the recursive call. -/
def htLayerM (skSeed : BitVec 128) (l remPos : Nat) (cur : Node × Node) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let sibN ← sibLeafM skSeed l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
  let found ← searchLoop (fun c => wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur.1 cur.2)
    (decodeHWotsT l (carryTarget l sibN)) (htMaxCtr l) 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← htLayerSignM skSeed l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htVf vHt)
      pure (some (ctrL, vHt, r))

/-- The layer after the sibling leaf: counter search for the target `tgt`, then the layer tree. -/
def htCoreM (skSeed : BitVec 128) (l remPos : Nat) (cur : Node × Node) (tgt : Nat) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let found ← searchLoop (fun c => wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur.1 cur.2)
    (decodeHWotsT l tgt) (htMaxCtr l) 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← htLayerSignM skSeed l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htVf vHt)
      pure (some (ctrL, vHt, r))

theorem htLayerM_eq (skSeed : BitVec 128) (l remPos : Nat) (cur : Node × Node) :
    htLayerM skSeed l remPos cur =
      (sibLeafM skSeed l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) >>= fun sibN =>
        htCoreM skSeed l remPos cur (carryTarget l sibN)) := rfl

theorem signHtLoopE_succ (skSeed : BitVec 128) (rem remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) :
    signHtLoopE skSeed (rem + 1) remPos cur s1s oths auths ctrs =
      (htLayerM skSeed (D_LAYERS - (rem + 1)) remPos cur >>= fun o =>
        match o with
        | none => pure (Sum.inl (D_LAYERS - (rem + 1)))
        | some (ctrL, vHt, r) =>
            signHtLoopE skSeed rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) r.1
              (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
              (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) r.2.2)
              (auths ++ carryClearAuth (D_LAYERS - (rem + 1)) r.2.1) (ctrL :: ctrs)) := by
  simp only [signHtLoopE, htLayerM, bind_assoc]
  congr 1
  funext sibN
  congr 1
  funext found
  rcases found with _ | ⟨ctrL, vHt⟩
  · simp
  · simp only [bind_assoc, pure_bind]

/-! ### 4. One `H_wots` trial (`sign_hwots_loop` → `bnez a0`) -/

def hwClobT : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwMem : List (Nat × Nat) := [(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1318)]

/-- `HBUF w1..w7` of the merged `H_wots` query. -/
def HbufTail (s : MachineState) (tree : Nat) (cur : Node × Node) : Prop :=
  s.getMem 4104#64 = BitVec.ofNat 64 tree ∧ s.getMem 4112#64 = nodeLo0 cur.1 ∧
  s.getMem 4120#64 = nodeLo1 cur.1 ∧ s.getMem 4128#64 = nodeLo0 cur.2 ∧
  s.getMem 4136#64 = nodeLo1 cur.2 ∧ s.getMem 4144#64 = 0#64 ∧ s.getMem 4152#64 = 0#64

theorem HbufTail.of_memEq {s t : MachineState} {tree : Nat} {cur : Node × Node} (h : HbufTail s tree cur)
    (hm : MemEqOutside hwMem s t) : HbufTail t tree cur := by
  have k : ∀ a : Word, 0x1008 ≤ a.toNat → a.toNat < 0x1200 → t.getMem a = s.getMem a := by
    intro a h1 h2
    apply hm a
    intro r hr
    simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (dsimp only; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨(k _ (by decide) (by decide)).trans h1, (k _ (by decide) (by decide)).trans h2,
    (k _ (by decide) (by decide)).trans h3, (k _ (by decide) (by decide)).trans h4,
    (k _ (by decide) (by decide)).trans h5, (k _ (by decide) (by decide)).trans h6,
    (k _ (by decide) (by decide)).trans h7⟩

theorem staticFree_hwMem : ∀ r ∈ hwMem, StaticFree r := by
  intro r hr; simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [StaticFree, SEL_LO]

theorem hwTrial (sk : SecretKey) (msg : Message) (l tree leaf ctr : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) (s : MachineState)
    (hpc : s.pc = 0x13f8#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx9 : s.getReg .x9 = hwBase l leaf cur)
    (htail : HbufTail s tree cur) (tgt : Nat) (htg : tgt < 2 ^ CARRY_BITS)
    (hcell : s.getMem 4984#64 = BitVec.ofNat 64 tgt) :
    SimRun signImage s (hQuery (wireHWots l tree leaf ctr cur.1 cur.2)) 478
      (fun t ans c =>
        c.steps ≤ 478 ∧ c.cycles ≤ 563 + ORACLE_QUERY_RISCV_CYCLES ∧
        RegsPreserved hwClobT s t ∧ MemEqOutside hwMem s t ∧
        (∀ v, decodeHWotsT l tgt ans = some v → t.pc = 0x1438#64 ∧
          t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
          ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
        (decodeHWotsT l tgt ans = none → t.pc = 0x142c#64)) := by
  have hst1 := symRun_reloc tSymW tIndepW tcW s hpc trivial
  set s1 := tSymW.res.st.toState s (tSymW.res.pc.eval s + (0x13f8#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x141c#64 := by simp only [s1, SymState.toState_pc, tSymW.res, E.eval]; decide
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
  refine (SignHMsg.SimRun.then_steps_var (M := 468) hPreHash ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  set s2 := writeHash s1 ans
  have hpc2 : s2.pc = 0x1420#64 := by rw [writeHash_pc, hpc1]; decide
  have hw := writeHash_getMem_words s1 ans
  rw [hs1_x12] at hw
  -- `mv a0, gp`
  have hst3 := symRun_reloc tSymMv tIndepMv tcMv s2 hpc2 trivial
  set s3 := tSymMv.res.st.toState s2 (tSymMv.res.pc.eval s2 + (0x1420#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x1424#64 := by simp only [s3, SymState.toState_pc, tSymMv.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved tPresMv s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tMemNilMv s2 _
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 l := by
    simp [s3, tSymMv.res, RegFile.get, E.eval, s2, hregs1 .x3 (by decide), hx3]
  -- `call decode_wots`
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x1428#64).setPC AutoLayout.SG_PC_decode_wots) :=
    Steps.of_jal_ra_code tcCdw 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x1428#64).setPC AutoLayout.SG_PC_decode_wots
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
  have hstat4 : SignStatic sk msg s4 :=
    hstat.of_memEqOutside hs4_x2 hm24
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  obtain ⟨t5, n5, c5, hst5, hn5, hc5, hdw⟩ :=
    decodeWotsC_spec codeAt_decodeWots_sign l hl ans s4 rfl ((hs4r .x10 (by decide)).trans hs3_x10) hstat4.ht
      ((hs4m _).trans hw.1) ((hs4m _).trans hw.2.1) ((hs4m _).trans hw.2.2.1)
  obtain ⟨hpc5, hfound5, hnone5, hregs5, hmem5⟩ := hdw
  have hpc5' : t5.pc = 0x1428#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- `j STUBT` (word 266)
  have hst6 := symRun_reloc tSymBr tIndepBr tcBr t5 hpc5' trivial
  set t6 := tSymBr.res.st.toState t5 (tSymBr.res.pc.eval t5 + (0x1428#64 - 0x1000#64))
  have hpc6 : t6.pc = 0x2898#64 := by simp only [t6, SymState.toState_pc, tSymBr.res, E.eval]; decide
  have hregs6 : RegsPreserved [] t5 t6 := SymState.regsPreserved tPresBr t5 _
  have hmem6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil tMemNilBr t5 _
  -- `beqz a0, fail`
  have hst7 := symRun_reloc tSymT2 tIndepT2 tcT2 t6 hpc6 trivial
  set t7 := tSymT2.res.st.toState t6 (tSymT2.res.pc.eval t6 + (0x2898#64 - 0x1000#64))
  have hregs7 : RegsPreserved [] t6 t7 := SymState.regsPreserved tPresT2 t6 _
  have hmem7 : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil tMemNilT2 t6 _
  have hr57 : ∀ rg, t7.getReg rg = t5.getReg rg := fun rg => (hregs7 rg (by simp)).trans (hregs6 rg (by simp))
  have hm57 : ∀ a, t7.getMem a = t5.getMem a := fun a => (hmem7 a).trans (hmem6 a)
  have r5 : RegsPreserved hwClobT s t5 := by
    have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s3 :=
      (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans hregs3
        (fun _ h => h) (by decide)
    have r2 : RegsPreserved [.x1] s3 s4 :=
      (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have r12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s4 := r1.trans r2 (by decide) (by decide)
    exact r12.trans hregs5 (by decide) (by decide)
  have hm5 : MemEqOutside hwMem s t5 := fun a ha => by
    rw [hmem5 a (fun r hr => by simp [decodeWotsMem] at hr; subst hr; exact ha _ (by simp [hwMem])),
      hm24 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [hwMem]))]
  have hcell7 : t7.getMem 4984#64 = BitVec.ofNat 64 tgt := by
    rw [hm57, hm5 _ (fun r hr => by
      simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide), hcell]
  have hfail : ∀ (u : MachineState) (k : Nat), Steps signImage t7 k k u → u.pc = 0x28ac#64 →
      RegsPreserved [.x5] t7 u → (∀ a, u.getMem a = t7.getMem a) →
      ∃ w, Steps signImage t7 (k + 1) (k + 1) w ∧ w.pc = 0x142c#64 ∧ RegsPreserved [.x5] t7 w ∧
        ∀ a, w.getMem a = t7.getMem a := by
    intro u k hk hpcu hru hmu
    have h := symRun_reloc tSymT5 tIndepT5 tcT5 u hpcu trivial
    exact ⟨_, Steps.of_eq (hk.trans h) rfl rfl, by simp only [SymState.toState_pc, tSymT5.res, E.eval]; decide,
      hru.trans (SymState.regsPreserved tPresT5 u _) (fun _ h => h) (by simp),
      fun a => (SymState.memEq_of_nil tMemNilT5 u _ a).trans (hmu a)⟩
  have hpay64 : carryPayload l ans < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (hWotsW0 ans).isLt
  obtain ⟨w, k, hk4, hstW, hrW, hmW, hfoundW, hnoneW⟩ : ∃ (w : MachineState) (k : Nat), k ≤ 4 ∧
      Steps signImage t7 k k w ∧ RegsPreserved [.x5] t7 w ∧ (∀ a, w.getMem a = t7.getMem a) ∧
      (∀ v, decodeHWotsT l tgt ans = some v → w.pc = 0x1438#64 ∧
        t5.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
        ∀ i < htL l, (t5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
      (decodeHWotsT l tgt ans = none → w.pc = 0x142c#64) := by
    cases hT : decodeHWotsT l (carryPayload l ans) ans with
    | none =>
      have h10 : t6.getReg .x10 = 0#64 := (hregs6 .x10 (by simp)).trans (hnone5 hT)
      have hpc7 : t7.pc = 0x28ac#64 := by
        simp only [t7, SymState.toState_pc, tSymT2.res, E.eval, CmpOp.eval, h10, beq_self_eq_true, ↓reduceIte]
        decide
      obtain ⟨w, hstw, hpcw, hrw, hmw⟩ := hfail t7 0 (Steps.refl t7) hpc7 (RegsPreserved.refl _ _) (fun _ => rfl)
      refine ⟨w, 1, by omega, hstw, hrw, hmw, fun v hv => ?_, fun _ => hpcw⟩
      rw [decodeHWotsT_eq_payload, hT, ite_self] at hv; cases hv
    | some v =>
      obtain ⟨h10, h11, h7, hdig⟩ := hfound5 v hT
      have h10' : t6.getReg .x10 = 1#64 := (hregs6 .x10 (by simp)).trans h10
      have hpc7 : t7.pc = 0x289c#64 := by
        simp only [t7, SymState.toState_pc, tSymT2.res, E.eval, CmpOp.eval, h10',
          show ((1#64 : Word) == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        decide
      have hst8 := symRun_reloc tSymT3 tIndepT3 tcT3 t7 hpc7 (by
        simp only [Result.obligs, tSymT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide)
      set t8 := tSymT3.res.st.toState t7 (tSymT3.res.pc.eval t7 + (0x289c#64 - 0x1000#64))
      have hregs8 : RegsPreserved [.x5] t7 t8 := SymState.regsPreserved tPresT3 t7 _
      have hmem8 : ∀ a, t8.getMem a = t7.getMem a := SymState.memEq_of_nil tMemNilT3 t7 _
      have h7x7 : t7.getReg .x7 = BitVec.ofNat 64 (carryPayload l ans) := (hr57 _).trans h7
      have hcmp : (BitVec.ofNat 64 (carryPayload l ans) != BitVec.ofNat 64 tgt) =
          decide (carryPayload l ans ≠ tgt) := by
        unfold CARRY_BITS at htg
        by_cases h : carryPayload l ans = tgt
        · simp [h]
        · have : BitVec.ofNat 64 (carryPayload l ans) ≠ BitVec.ofNat 64 tgt := by
            intro he; have := congrArg BitVec.toNat he
            rw [bv_ofNat_toNat_of_lt hpay64, bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
          simp [h, this]
      have hpc8 : t8.pc = if carryPayload l ans = tgt then 0x28a8#64 else 0x28ac#64 := by
        have e : t8.pc = (if (t7.getReg .x7 != t7.getMem 4984#64) then 0x1000#64 + 16#64 else 0x1000#64 + 12#64) +
            (0x289c#64 - 0x1000#64) := by
          simp only [t8, SymState.toState_pc, tSymT3.res, E.eval, CmpOp.eval, BinOp.eval] <;> rfl
        rw [e, h7x7, hcell7, hcmp]
        by_cases h : carryPayload l ans = tgt
        · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
        · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]; decide
      by_cases hpt : carryPayload l ans = tgt
      · have hpc8' : t8.pc = 0x28a8#64 := by rw [hpc8, if_pos hpt]
        have hst9 := symRun_reloc tSymT4 tIndepT4 tcT4 t8 hpc8' trivial
        refine ⟨_, 4, le_rfl, Steps.of_eq (hst8.trans hst9) rfl rfl,
          hregs8.trans (SymState.regsPreserved tPresT4 t8 _) (fun _ h => h) (by simp),
          fun a => (SymState.memEq_of_nil tMemNilT4 t8 _ a).trans (hmem8 a), fun v' hv' => ?_, fun hn => ?_⟩
        · rw [decodeHWotsT_eq_payload, if_pos hpt, hT] at hv'
          obtain rfl : v = v' := Option.some.inj hv'
          exact ⟨by simp only [SymState.toState_pc, tSymT4.res, E.eval]; decide, h11, hdig⟩
        · rw [decodeHWotsT_eq_payload, if_pos hpt, hT] at hn; cases hn
      · have hpc8' : t8.pc = 0x28ac#64 := by rw [hpc8, if_neg hpt]
        obtain ⟨w, hstw, hpcw, hrw, hmw⟩ := hfail t8 3 (Steps.of_eq hst8 rfl rfl) hpc8' hregs8 hmem8
        refine ⟨w, 4, le_rfl, hstw, hrw, hmw, fun v' hv' => ?_, fun _ => hpcw⟩
        rw [decodeHWotsT_eq_payload, if_neg hpt] at hv'; cases hv'
  have hstAll : Steps signImage s2 (1 + 1 + n5 + 1 + 1 + k) (1 + 1 + c5 + 1 + 1 + k) w :=
    Steps.of_eq ((hst3.trans (hj4.trans (hst5.trans (hst6.trans hst7)))).trans hstW)
      (by rw [show tSymMv.res.steps = 1 from rfl, show tSymBr.res.steps = 1 from rfl,
        show tSymT2.res.steps = 1 from rfl]; omega)
      (by rw [show tSymMv.res.cycles = 1 from rfl, show tSymBr.res.cycles = 1 from rfl,
        show tSymT2.res.cycles = 1 from rfl]; omega)
  refine ⟨1 + 1 + n5 + 1 + 1 + k, 1 + 1 + c5 + 1 + 1 + k, w, by omega, hstAll, ?_⟩
  have hrw5 : ∀ rg, rg ≠ .x5 → w.getReg rg = t5.getReg rg := fun rg h =>
    (hrW rg (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h)).trans (hr57 rg)
  have hmw5 : ∀ a, w.getMem a = t5.getMem a := fun a => (hmW a).trans (hm57 a)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wireHWots]; omega
  · have r7 : RegsPreserved hwClobT s t7 :=
      (r5.trans hregs6 (fun _ h => h) (by simp)).trans hregs7 (fun _ h => h) (by simp)
    exact r7.trans hrW (fun _ h => h) (by decide)
  · intro a ha
    rw [hmw5, hm5 a ha]
  · intro v hv
    obtain ⟨hpcw, h11, hdig⟩ := hfoundW v hv
    refine ⟨hpcw, by rw [hrw5 _ (by decide)]; exact h11, fun i hi => ?_⟩
    rw [getByte_of_getMem (hmw5 _)]; exact hdig i hi
  · exact hnoneW

/-! ### 5. The counter search `sign_hwots_loop` against `searchLoop` -/

theorem hwSearch (sk : SecretKey) (msg : Message) (l tree leaf : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (tgt : Nat) (htg : tgt < 2 ^ CARRY_BITS) :
    ∀ (fuel ctr : Nat) (s : MachineState), 1 ≤ fuel → ctr + fuel = htMaxCtr l →
      s.pc = 0x13f8#64 → SignStatic sk msg s → s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr → s.getReg .x9 = hwBase l leaf cur →
      s.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) → HbufTail s tree cur →
      s.getMem 4984#64 = BitVec.ofNat 64 tgt →
      SimRun signImage s (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsT l tgt) fuel ctr)
        (481 * fuel)
        (fun t res c =>
          c.steps ≤ 481 * fuel ∧ c.cycles ≤ (566 + ORACLE_QUERY_RISCV_CYCLES) * fuel ∧
          RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
          match res with
          | none => t.pc = 0x2708#64
          | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x1438#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
              ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) := by
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hstat hx3 hx8 hx9 hx21 htail hcell
    have hctr : ctr < htMaxCtr l := by omega
    have hT := hwTrial sk msg l tree leaf ctr cur hl hlf (by omega) s hpc hstat hx3 hx8 hx9 htail tgt htg hcell
    rw [searchLoop_succ']
    refine (SimRun.bind hT (m₂ := 3 + 481 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 3 + 481 * fuel' ∧ c.cycles ≤ 3 + (566 + ORACLE_QUERY_RISCV_CYCLES) * fuel' ∧
        RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
        match res with
        | none => t.pc = 0x2708#64
        | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x1438#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
            ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i)
      (fun t ans c₁ hP _ => ?_)).conseq (by omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hfound, hnone⟩ := hP
      have htx8 : t.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregsT .x8 (by decide), hx8]
      have hregsT' : RegsPreserved hwClob s t := hregsT.mono (by decide)
      cases hdw : decodeHWotsT l tgt ans with
      | some v =>
        obtain ⟨hpcT, hx11T, hdigT⟩ := hfound v hdw
        refine (SimRun.of_steps_val (some (ctr, v)) (Steps.refl t)).conseq (by omega) ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregsT', hmemT, hctr, hpcT, htx8, hx11T, decodeHWotsT_valid hdw, hdigT⟩
      | none =>
        have hpcT := hnone hdw
        have hst1 := symRun_reloc tSymNx tIndepNx tcNx t hpcT trivial
        set t1 := tSymNx.res.st.toState t (tSymNx.res.pc.eval t + (0x142c#64 - 0x1000#64))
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
          have hpc1 : t1.pc = 0x1434#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            decide
          have hstJ := symRun_reloc tSymJ tIndepJ tcJ t1 hpc1 trivial
          set t2 := tSymJ.res.st.toState t1 (tSymJ.res.pc.eval t1 + (0x1434#64 - 0x1000#64))
          have hpc2 : t2.pc = 0x2708#64 := by simp only [t2, SymState.toState_pc, tSymJ.res, E.eval]; decide
          refine (SimRun.of_steps_val none (hst1.trans hstJ)).conseq (by simp [tSymNx.res, tSymJ.res]) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by simp [tSymNx.res, tSymJ.res], by simp [tSymNx.res, tSymJ.res],
            hregs_s1.trans (SymState.regsPreserved tPresJ t1 _) (fun _ h => h) (by simp),
            fun a ha => (SymState.memEq_of_nil tMemNilJ t1 _ a).trans (hmem_s1 a ha), hpc2⟩
        | succ f'' =>
          have hlt : ctr + 1 < htMaxCtr l := by omega
          have hpc1 : t1.pc = 0x13f8#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hlt, decide_true, ↓reduceIte]
            decide
          have hstat1 : SignStatic sk msg t1 :=
            hstat.of_memEqOutside (hregs_s1 .x2 (by decide)) hmem_s1 staticFree_hwMem
          have hrec := ih (ctr + 1) t1 (by omega) (by omega) hpc1 hstat1
            (by rw [hregs_s1 .x3 (by decide), hx3]) ht1x8 (by rw [hregs_s1 .x9 (by decide), hx9])
            (by rw [hregs_s1 .x21 (by decide), hx21]) (htail.of_memEq hmem_s1)
            (by rw [hmem_s1 _ (fun r hr => by
              simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> decide), hcell])
          refine (SimRun.steps_then hst1 hrec).conseq (by rw [show tSymNx.res.steps = 2 from rfl]; omega) ?_
          rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
          refine ⟨by simp [ExecCost.add, tSymNx.res]; omega, by simp [ExecCost.add, tSymNx.res]; omega,
            hregs_s1.trans hregs' (fun _ h => h) (fun _ h => h), hmem_s1.trans hmem', hm'⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hs1, hc1, _⟩, _, ⟨hs2, hc2, hregs, hmem, hm⟩, _, rfl⟩ _
      refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega,
        hregs, hmem, hm⟩

/-! ### 6. Straight-line pieces: `sign_ht_loop` prefix, `sign_hwots_ok`, loop tail -/

theorem htPre (sk : SecretKey) (msg : Message) (l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hrp : remPos < 2 ^ 37) (s : MachineState) (hpc : s.pc = 0x135c#64) (hstat : SignStatic sk msg s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    ∃ u, Steps signImage s 39 39 u ∧ u.pc = 0x13f8#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27, .x28] s u ∧
      MemEqOutside [(0x1008, 0x1040)] s u ∧
      u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
      u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
      u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
      HbufTail u (remPos / 2 ^ htHeight l) cur := by
  obtain ⟨m0, mL, mW, mM, _, _⟩ := htp_mem s l hl hstat.ht
  have hh : htHeight l < 64 := by interval_cases l <;> decide
  have hW : 1 ≤ htW l ∧ htW l < 0x10000000 := by interval_cases l <;> decide
  have hobl : tSymPre.res.obligs s := by
    simp only [Result.obligs, tSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, sh7]
    exact ⟨htp_valid l 64 hl (by omega) (by omega), htp_valid l 16 hl (by omega) (by omega),
      htp_valid l 8 hl (by omega) (by omega), htp_valid l 0 hl (by omega) (by omega)⟩
  have hst := symRun_reloc tSymPre tIndepPre tcPre s hpc hobl
  set u := tSymPre.res.st.toState s (tSymPre.res.pc.eval s + (0x135c#64 - 0x1000#64))
  have hc16 : s.getMem 10832#64 = BitVec.ofNat 64 (nodeHiBit cur.1) := by
    rw [show (10832#64 : Word) = ADDR_CHILD + 16#64 by decide]; exact hch.2.2.1
  have hc48 : s.getMem 10864#64 = BitVec.ofNat 64 (nodeHiBit cur.2) := by
    rw [show (10864#64 : Word) = ADDR_CHILD + 48#64 by decide]; exact hch.2.2.2.2.2
  have hu20 : u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
    simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_mask_eq remPos (htHeight l) (by omega) hh
  have hu18 : u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
    simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_shr_eq remPos (htHeight l) (by omega) hh
  refine ⟨u, hst, ?_, SymState.regsPreserved tPresPre s _, ?_, ?_, ?_, hu18, ?_, hu20, ?_, ?_, ?_, ?_⟩
  · simp only [u, SymState.toState_pc, tSymPre.res, E.eval]; decide
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1008, 0x1040) (by simp)
    simp only [tSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; rw [heq] at h0; simp at h0)
  · simp [u, tSymPre.res, RegFile.get, E.eval]
  · have h9 : u.getReg .x9 = ((((s.getMem 10832#64 ||| (s.getMem 10864#64 <<< 1)) <<< 48) ||| 4#64) |||
        (s.getReg .x3 <<< 8)) ||| (u.getReg .x20 <<< 12) := by
      simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, sh1, sh8, sh12, sh48]
    rw [h9, hu20, hc16, hc48, hx3]; rfl
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, m0]
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mM]
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mL]
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mW]
    exact BgsOwnerBase.bv_ofNat_sub1_small hW.1 hW.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hu18]; simp [u, tSymPre.res, memEval, Addr.eval, RegFile.get]
    · rw [← hch.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch.2.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch.2.2.2.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch.2.2.2.2.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · simp [u, tSymPre.res, memEval, Addr.eval, E.eval]
    · simp [u, tSymPre.res, memEval, Addr.eval, E.eval]

/-- The `CTRS` cells written by `sign_hwots_ok` (`CTRS[1 + l]` and `CTRS[6]`). -/
def okMem (l : Nat) : List (Nat × Nat) := [(0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388)]

theorem ctrs48_ne (l : Nat) (hl : l < 4) : (4992#64 : Word) ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

theorem hwOk (sk : SecretKey) (msg : Message) (l ctr sI : Nat) (hl : l < 4) (s : MachineState)
    (hpc : s.pc = 0x1438#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 sI) :
    ∃ u, Steps signImage s 15 15 u ∧ u.pc = AutoLayout.SG_PC_ht_build_tree ∧
      u.getReg .x1 = 0x1474#64 ∧ u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
      u.getReg .x9 = BitVec.ofNat 64 l ∧ u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
      RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s u ∧ MemEqOutside (okMem l) s u ∧
      u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      u.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr := by
  have hobl : tSymOk1.res.obligs s := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx3]; decide)
  have hst1 := symRun_reloc tSymOk1 tIndepOk1 tcOk1 s hpc hobl
  set s1 := tSymOk1.res.st.toState s (tSymOk1.res.pc.eval s + (0x1438#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1454#64 := by simp only [s1, SymState.toState_pc, tSymOk1.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved tPresOk1 s _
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
  have hsf : ∀ r ∈ okMem l, StaticFree r := by
    intro r hr
    simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)
  have hstat1 : SignStatic sk msg s1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1 hsf
  have hx3' : s1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  obtain ⟨_, _, _, _, mOB, mAB⟩ := htp_mem s1 l hl hstat1.ht
  have hobl2 : tSymOk2.res.obligs s1 := by
    simp only [Result.obligs, tSymOk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3', sh7]
    exact ⟨htp_valid l 104 hl (by omega) (by omega), htp_valid l 72 hl (by omega) (by omega)⟩
  have hst2 := symRun_reloc tSymOk2 tIndepOk2 tcOk2 s1 hpc1 hobl2
  set s2 := tSymOk2.res.st.toState s1 (tSymOk2.res.pc.eval s1 + (0x1454#64 - 0x1000#64))
  have hpc2 : s2.pc = 0x1470#64 := by simp only [s2, SymState.toState_pc, tSymOk2.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s1 s2 := SymState.regsPreserved tPresOk2 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilOk2 s1 _
  have hj := Steps.of_jal_ra_code (s := s2) tcCbt 0 _ _ rfl rfl 0x1474#64 AutoLayout.SG_PC_ht_build_tree rfl
    (by decide) (by rw [hpc2]; rfl)
  set u := (s2.setReg .x1 0x1474#64).setPC AutoLayout.SG_PC_ht_build_tree
  have hum : ∀ a, u.getMem a = s2.getMem a := fun a => by
    simp only [u, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hur : ∀ rg, rg ≠ .x1 → u.getReg rg = s2.getReg rg := fun rg h => by
    simp only [u, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  refine ⟨u, Steps.of_eq (hst1.trans (hst2.trans hj)) (by simp [tSymOk1.res, tSymOk2.res])
    (by simp [tSymOk1.res, tSymOk2.res]), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · rw [hur .x8 (by decide)]
    simp only [s2, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hx3', sh7, mAB]
  · rw [hur .x9 (by decide)]; simp [s2, tSymOk2.res, RegFile.get, E.eval, hx3']
  · rw [hur .x21 (by decide)]
    simp only [s2, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hx3', sh7, mOB]
  · have r3 : RegsPreserved [.x1] s2 u :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have r12 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s s2 := hregs1.trans hregs2 (by decide) (by decide)
    exact r12.trans r3 (by decide) (by decide)
  · intro a ha; rw [hum, hmem2, hmem1 a ha]
  · rw [hum, hmem2, show ADDR_CTRS + 48#64 = 4992#64 by decide, hmB]
  · rw [hum, hmem2, hmA]

/-- Loop tail (`rel 285..288`): `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`. -/
theorem narrW_AB_valid (l : Nat) (hl : l < 4) : accessValid (narrW (141 + htAuthBase l) 0) 8 = true := by
  interval_cases l <;> decide

/-- Loop tail: the clear stub `STUBC` (word `285` jumps there) zeroes the carried bits of the layer's level-0
    authentication node in `NARR`, then runs the displaced `tp = s2; gp++; blt gp, 4`. -/
theorem htTail (l : Nat) (hl : l < 4) (n : Node) (u : MachineState) (hpc : u.pc = 0x1474#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l))
    (hn : NarrAt u (141 + htAuthBase l) n) :
    ∃ (v : MachineState) (k : Nat), Steps signImage u k k v ∧ k ≤ 19 ∧
      v.pc = (if l + 1 < 4 then 0x2808#64 else 0x1484#64) ∧
      v.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧ v.getReg .x4 = u.getReg .x18 ∧
      RegsPreserved [.x3, .x4, .x5, .x6, .x7, .x28] u v ∧
      MemEqOutside [(0x3000 + 32 * (141 + htAuthBase l), 0x3000 + 32 * (141 + htAuthBase l) + 8)] u v ∧
      NarrAt v (141 + htAuthBase l) (carryClear l n) := by
  have hab : 141 + htAuthBase l < N_NARR := by interval_cases l <;> decide
  have hst0 := symRun_reloc tSymPost tIndepPost tcPost u hpc trivial
  set u1 := tSymPost.res.st.toState u (tSymPost.res.pc.eval u + (0x1474#64 - 0x1000#64)) with hu1d
  have hpc1 : u1.pc = 0x28b0#64 := by simp only [u1, SymState.toState_pc, tSymPost.res, E.eval]; decide
  have hr1 : RegsPreserved [] u u1 := SymState.regsPreserved tPresPost u _
  have hm1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilPost u _
  have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hr1 .x3 (by simp)).trans hx3
  have h1x8 : u1.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := (hr1 .x8 (by simp)).trans hx8
  have hw1 : u1.getMem (narrW (141 + htAuthBase l) 0) = nodeLo0 n := (hm1 _).trans hn.1
  have hobl : tSymC1.res.obligs u1 := by
    simp only [Result.obligs, tSymC1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h1x8,
      addrWord l hl]
    first
      | exact narrW_AB_valid l hl
      | exact ⟨narrW_AB_valid l hl, narrW_AB_valid l hl⟩
  have hst1 := symRun_reloc tSymC1 tIndepC1 tcC1 u1 hpc1 hobl
  set u2 := tSymC1.res.st.toState u1 (tSymC1.res.pc.eval u1 + (0x28b0#64 - 0x1000#64)) with hu2d
  have hpc2 : u2.pc = 0x28e4#64 := by simp only [u2, SymState.toState_pc, tSymC1.res, E.eval]; decide
  have hr2 : RegsPreserved [.x5, .x6, .x7, .x28] u1 u2 := SymState.regsPreserved tPresC1 u1 _
  have hM2 : ∀ a, u2.getMem a =
      if a = narrW (141 + htAuthBase l) 0 then nodeLo0 (carryClear l n) else u1.getMem a := fun a => by
    simp only [u2, SymState.toState_getMem, tSymC1.res, memEval, Addr.eval, E.eval, BinOp.eval, h1x8, h1x3,
      addrWord l hl, hw1]
    by_cases ha : a = narrW (141 + htAuthBase l) 0
    · rw [if_pos ha, if_pos ha]
      have h := clearWord l n
      rw [← sgOff l hl] at h
      exact h
    · rw [if_neg ha, if_neg ha]
  have hst2 := symRun_reloc tSymC2 tIndepC2 tcC2 u2 hpc2 trivial
  set u3 := tSymC2.res.st.toState u2 (tSymC2.res.pc.eval u2 + (0x28e4#64 - 0x1000#64)) with hu3d
  have hr3 : RegsPreserved [.x3, .x4, .x5] u2 u3 := SymState.regsPreserved tPresC2 u2 _
  have hm3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil tMemNilC2 u2 _
  have h2x3 : u2.getReg .x3 = BitVec.ofNat 64 l := (hr2 .x3 (by decide)).trans h1x3
  have h3x3 : u3.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
    simp [u3, tSymC2.res, RegFile.get, E.eval, BinOp.eval, h2x3, bv_ofNat_add]
  have h3x4 : u3.getReg .x4 = u.getReg .x18 := by
    have e : u3.getReg .x4 = u2.getReg .x18 := by simp [u3, tSymC2.res, RegFile.get, E.eval, BinOp.eval]
    rw [e, hr2 .x18 (by decide), hr1 .x18 (by simp)]
  have hpc3 : u3.pc = if l + 1 < 4 then 0x2808#64 else 0x28f4#64 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [u3, SymState.toState_pc, tSymC2.res, E.eval, BinOp.eval, CmpOp.eval, h2x3]; decide)
  have hr03 : RegsPreserved [.x3, .x4, .x5, .x6, .x7, .x28] u u3 :=
    ((hr1.trans hr2 (c := [.x3, .x4, .x5, .x6, .x7, .x28]) (by simp) (by decide)).trans hr3
      (fun _ h => h) (by decide))
  have hm03 : MemEqOutside [(0x3000 + 32 * (141 + htAuthBase l), 0x3000 + 32 * (141 + htAuthBase l) + 8)] u u3 := by
    intro a ha
    have h0 := ha _ (List.mem_cons_self)
    rw [hm3, hM2, if_neg (fun heq => by
      rw [heq, narrW_toNat hab (by decide)] at h0; simp only at h0; omega), hm1]
  have hna : ∀ w : MachineState, (∀ a, w.getMem a = u3.getMem a) → NarrAt w (141 + htAuthBase l) (carryClear l n) := by
    intro w hw
    have hne : ∀ k, k = 8 ∨ k = 16 → narrW (141 + htAuthBase l) k ≠ narrW (141 + htAuthBase l) 0 := by
      intro k hk heq
      have := congrArg BitVec.toNat heq
      rw [narrW_toNat hab (by omega), narrW_toNat hab (by decide)] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hw, hm3, hM2, if_pos rfl]
    · rw [hw, hm3, hM2, if_neg (hne 8 (Or.inl rfl)), hm1, nodeLo1_clear]; exact hn.2.1
    · rw [hw, hm3, hM2, if_neg (hne 16 (Or.inr rfl)), hm1, nodeHiBit_clear]; exact hn.2.2
  by_cases hlt : l + 1 < 4
  · exact ⟨u3, 18, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl, by omega, by rw [hpc3, if_pos hlt, if_pos hlt],
      h3x3, h3x4, hr03, hm03, hna u3 (fun _ => rfl)⟩
  · have hpc3' : u3.pc = 0x28f4#64 := by rw [hpc3, if_neg hlt]
    have hst3 := symRun_reloc tSymC3 tIndepC3 tcC3 u3 hpc3' trivial
    set u4 := tSymC3.res.st.toState u3 (tSymC3.res.pc.eval u3 + (0x28f4#64 - 0x1000#64)) with hu4d
    have hr4 : RegsPreserved [] u3 u4 := SymState.regsPreserved tPresC3 u3 _
    have hm4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil tMemNilC3 u3 _
    refine ⟨u4, 19, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, le_rfl, ?_,
      (hr4 .x3 (by simp)).trans h3x3, (hr4 .x4 (by simp)).trans h3x4, hr03.trans hr4 (fun _ h => h) (by simp),
      fun a ha => (hm4 a).trans (hm03 a ha), hna u4 hm4⟩
    rw [if_neg hlt]; simp only [u4, SymState.toState_pc, tSymC3.res, E.eval]; decide

/-! ### 7. Layer facts, frames, list helpers -/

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

/-- Footprint of one layer's `ht_build_tree` call (scratch, stack frame, the layer's `NARR` slots). -/
def treeMem (l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2980), (0x2a00, 0x2a80),
   (SEL_LO - 48, SEL_LO), narrRng (8 + l) (8 + l), narrRng (13 + htOthBase l) (13 + htOthBase l + htL l - 2),
   narrRng (141 + htAuthBase l) (141 + htAuthBase l + htHeight l - 1)]

/-- Footprint of one whole layer. -/
def layerMem (l : Nat) : List (Nat × Nat) :=
  hwMem ++ (0x1008, 0x1040) :: (0x1378, 0x1380) :: okMem l ++ treeMem l

theorem treeMem_gap (l a : Nat) (h1 : 0x1220 ≤ a) (h2 : a < 0x1600) :
    ∀ r ∈ treeMem l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  simp only [treeMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SEL_LO]; omega)

theorem hbtFrame_memEq {l leaf sI : Nat} (hl : l < 4) (hsI : sI < htL l) {u t : MachineState}
    (hsp : u.getReg .x2 = SEL_BASE)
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
    · rw [show SEL_BASE.toNat = SEL_LO from rfl]; exact ha _ (by simp [treeMem])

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

theorem staticFree_okMem (l : Nat) (hl : l < 4) : ∀ r ∈ okMem l, StaticFree r := by
  intro r hr
  simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)

theorem digits_toNat (i : Nat) (hi : i < 24) : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
  simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 7b. The sibling leaf before the search (stub `STUBL`, one `hbt_leaf_loop` pass, `CONT`) -/

def PRE_STEPS : Nat := 55050
def PRE_CYCLES : Nat := 314050

def preClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x26, .x27, .x28,
   .x29, .x30, .x31]

def preMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1378, 0x1380), (0x2800, 0x2980), (0x2a00, 0x2a10), (SEL_LO - 48, SEL_LO)]

set_option maxHeartbeats 1600000 in
/-- **Sibling leaf.** From the stub entry (`0x2808`, `gp = l`, `tp = remPos`) the machine pushes an
    `ht_build_tree` frame whose return address is the stub's continuation, runs one `hbt_leaf_loop` pass on the
    sibling of the signing leaf with height `0` and no target (so the routine's epilogue follows at once), and
    leaves the leaf's carried byte in the scratch cell `0x1378`; control is at `sign_ht_loop`. -/
theorem preLeaf (sk : SecretKey) (msg : Message) (l remPos : Nat) (hl : l < 4) (hrp : remPos < 2 ^ 37)
    (hpres : remPos % 2 ^ htHeight l < htN l) (s : MachineState) (hpc : s.pc = 0x2808#64)
    (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos) :
    SimRun signImage s (sibLeafM (skSeedOf sk) l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)) PRE_STEPS
      (fun t nd c => t.pc = 0x135c#64 ∧ t.getMem 4984#64 = BitVec.ofNat 64 (carryTarget l nd) ∧
        RegsPreserved preClob s t ∧ MemEqOutside preMem s t ∧ c.steps ≤ PRE_STEPS ∧ c.cycles ≤ PRE_CYCLES) := by
  obtain ⟨m0, mL, mW, _, _, _⟩ := htp_mem s l hl hstat.ht
  have hh : htHeight l < 64 := by interval_cases l <;> decide
  have hW : 1 ≤ htW l ∧ htW l < 0x10000000 := by interval_cases l <;> decide
  have hsp := hstat.sp
  set sib := sibIdx (remPos % 2 ^ htHeight l) with hsibd
  have hsibN : sib < htN l := sib_pres l _ hl hpres
  have hsib4096 : sib < 4096 := lt_of_lt_of_le hsibN (le_trans (BuildTree.htN_le_1024 l) (by decide))
  -- STUBL, frame push (8 words)
  have hobl0 : tSymSL.res.obligs s := by
    simp only [Result.obligs, tSymSL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]
    decide
  have hst0 := symRun_reloc tSymSL tIndepSL tcSL s hpc hobl0
  set s0 := tSymSL.res.st.toState s (tSymSL.res.pc.eval s + (0x2808#64 - 0x1000#64)) with hs0d
  have hpc0 : s0.pc = 0x2828#64 := by simp only [s0, SymState.toState_pc, tSymSL.res, E.eval]; decide
  have hregs0 : RegsPreserved [.x1, .x2] s s0 := SymState.regsPreserved tPresSL s _
  have hm0' : ∀ a : Word, s0.getMem a = memEval s tSymSL.res.st.mem a := fun a => SymState.toState_getMem _ _ _ a
  have hmem0 : MemEqOutside [(SEL_LO - 48, SEL_LO)] s s0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (SEL_LO - 48, SEL_LO) (by simp)
    simp only [tSymSL.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, hsp]; intro heq; rw [heq] at h0; revert h0; decide)
  have hk0 : ∀ a : Word, a.toNat < SEL_LO - 48 → s0.getMem a = s.getMem a := fun a ha =>
    hmem0 a (fun r hr => by simp at hr; subst hr; left; exact ha)
  have h0x2 : s0.getReg .x2 = SEL_BASE - 48#64 := by
    simp only [s0, SymState.toState_getReg, tSymSL.res, RegFile.get, E.eval, BinOp.eval, hsp]; decide
  have h0x3 : s0.getReg .x3 = BitVec.ofNat 64 l := (hregs0 .x3 (by decide)).trans hx3
  have h0x4 : s0.getReg .x4 = BitVec.ofNat 64 remPos := (hregs0 .x4 (by decide)).trans hx4
  have hta : ∀ k, k < 128 → (BitVec.ofNat 64 l <<< 7 + BitVec.ofNat 64 (11264 + k)).toNat < SEL_LO - 48 := by
    intro k hk; rw [htp_toNat l k hl hk]; unfold SEL_LO; omega
  have m0s : s0.getMem (BitVec.ofNat 64 l <<< 7 + 11264#64) = BitVec.ofNat 64 (htHeight l) := by
    rw [hk0 _ (hta 0 (by omega))]; exact m0
  have mLs : s0.getMem (BitVec.ofNat 64 l <<< 7 + 11272#64) = BitVec.ofNat 64 (htL l) := by
    rw [hk0 _ (hta 8 (by omega))]; exact mL
  have mWs : s0.getMem (BitVec.ofNat 64 l <<< 7 + 11280#64) = BitVec.ofNat 64 (htW l) := by
    rw [hk0 _ (hta 16 (by omega))]; exact mW
  -- STUBL, registers (19 words, ends in `j hbt_leaf_loop`)
  have hobl : tSymSM.res.obligs s0 := by
    simp only [Result.obligs, tSymSM.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h0x3, sh7]
    exact ⟨htp_valid l 16 hl (by omega) (by omega), htp_valid l 8 hl (by omega) (by omega),
      htp_valid l 0 hl (by omega) (by omega)⟩
  have hst1' := symRun_reloc tSymSM tIndepSM tcSM s0 hpc0 hobl
  set s1 := tSymSM.res.st.toState s0 (tSymSM.res.pc.eval s0 + (0x2828#64 - 0x1000#64)) with hs1d
  have hst1 : Steps signImage s 27 27 s1 := Steps.of_eq (hst0.trans hst1') rfl rfl
  have hpc1 : s1.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, tSymSM.res, E.eval]; decide
  have hregsM : RegsPreserved [.x5, .x6, .x9, .x17, .x18, .x19, .x20, .x22, .x26, .x27] s0 s1 :=
    SymState.regsPreserved tPresSM s0 _
  have hregs1 : RegsPreserved [.x1, .x2, .x5, .x6, .x9, .x17, .x18, .x19, .x20, .x22, .x26, .x27] s s1 :=
    hregs0.trans hregsM (by decide) (by decide)
  have hmM : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil tMemNilSM s0 _
  have hmem1 : MemEqOutside [(SEL_LO - 48, SEL_LO)] s s1 := fun a ha => (hmM a).trans (hmem0 a ha)
  have hfr0 : s1.getMem (SEL_BASE - 48#64) = 0x2874#64 := by
    rw [hmM, hm0']; simp [tSymSL.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, SEL_BASE]
  have hfr8 : s1.getMem (SEL_BASE - 48#64 + 8#64) = s.getReg .x22 := by
    rw [hmM, hm0']; simp [tSymSL.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, SEL_BASE]
  have hfr16 : s1.getMem (SEL_BASE - 48#64 + 16#64) = s.getReg .x23 := by
    rw [hmM, hm0']; simp [tSymSL.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, SEL_BASE]
  have hfr24 : s1.getMem (SEL_BASE - 48#64 + 24#64) = s.getReg .x24 := by
    rw [hmM, hm0']; simp [tSymSL.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, SEL_BASE]
  have hfr32 : s1.getMem (SEL_BASE - 48#64 + 32#64) = s.getReg .x25 := by
    rw [hmM, hm0']; simp [tSymSL.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, SEL_BASE]
  have h1x2 : s1.getReg .x2 = SEL_BASE - 48#64 := (hregsM .x2 (by decide)).trans h0x2
  have h1x9 : s1.getReg .x9 = BitVec.ofNat 64 l := by
    simp only [s1, SymState.toState_getReg, tSymSM.res, RegFile.get, E.eval, BinOp.eval, h0x3]
  have h1x17 : s1.getReg .x17 = 1#64 := by simp [s1, tSymSM.res, RegFile.get, E.eval]
  have h1x18 : s1.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
    simp only [s1, SymState.toState_getReg, tSymSM.res, RegFile.get, E.eval, BinOp.eval, h0x3, h0x4, sh7, m0s]
    exact bv_shr_eq remPos (htHeight l) (by omega) hh
  have h1x19 : s1.getReg .x19 = 0#64 := by simp [s1, tSymSM.res, RegFile.get, E.eval]
  have h1x20 : s1.getReg .x20 = BuildTree.targetLeafWord none := by
    simp [s1, tSymSM.res, RegFile.get, E.eval, BuildTree.targetLeafWord]
  have h1x22 : s1.getReg .x22 = BitVec.ofNat 64 sib := by
    have e : s1.getReg .x22 = (s0.getReg .x4 &&& ((1#64 <<< ((s0.getMem (BitVec.ofNat 64 l <<< 7 + 11264#64)).toNat % 64)) +
        18446744073709551615#64)) ^^^ 1#64 := by
      simp only [s1, SymState.toState_getReg, tSymSM.res, RegFile.get, E.eval, BinOp.eval, h0x3, sh7]
    rw [e, m0s, h0x4, bv_mask_eq remPos (htHeight l) (by omega) hh, BuildTree.bv_ofNat_xor_one, hsibd, sibIdx_eq_xor]
  have h1x26 : s1.getReg .x26 = BitVec.ofNat 64 (htL l) := by
    simp only [s1, SymState.toState_getReg, tSymSM.res, RegFile.get, E.eval, BinOp.eval, h0x3, sh7, mLs]
  have h1x27 : s1.getReg .x27 = BitVec.ofNat 64 (htW l - 1) := by
    simp only [s1, SymState.toState_getReg, tSymSM.res, RegFile.get, E.eval, BinOp.eval, h0x3, sh7, mWs]
    exact BgsOwnerBase.bv_ofNat_sub1_small hW.1 hW.2
  have hk1 : ∀ a : Word, a.toNat < SEL_LO - 48 → s1.getMem a = s.getMem a := fun a ha =>
    hmem1 a (fun r hr => by simp at hr; subst hr; left; exact ha)
  have hN : s1.getMem (BuildTree.htNAddr l) = BitVec.ofNat 64 (htN l) := by
    rw [hk1 _ (by rw [BuildTree.htNAddr_toNat l (by omega)]; unfold SEL_LO; omega)]
    have h := hstat.ht l hl
    simp only at h
    rw [← BuildTree.htNAddr_eq_table l hl]; exact h.2.2.2.2.2.2.2.2.2.2.1
  -- the leaf
  have hLeaf := BuildTree.hbtLeaf_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) l (remPos / 2 ^ htHeight l)
    sib (s1.getReg .x21).toNat 0 none none SEL_BASE (by omega) hsib4096 (fun x hx => nomatch hx)
    (fun hx => nomatch hx) hsibN (by decide) (by decide) (by decide) s1 hpc1 h1x2 h1x9 h1x18 h1x20
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) h1x22 h1x26 h1x27 h1x17
    (by rw [hk1 _ (by decide)]; exact hstat.seed.1) (by rw [hk1 _ (by decide)]; exact hstat.seed.2) hN
    (fun hx => nomatch hx)
  have hideal : sibLeafM (skSeedOf sk) l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) =
      (leafM (skSeedOf sk) l (remPos / 2 ^ htHeight l) sib (BuildTree.leafSaveV none none sib) >>=
        fun r => pure (merkleNodeOf r.1)) := by
    unfold sibLeafM
    rw [treehashM, if_pos hsibN]
    simp only [bind_assoc, pure_bind]
    rfl
  rw [hideal]
  refine (SimRun.steps_then hst1 (SimRun.bind hLeaf (m₂ := 18)
    (P₂ := fun _ _ _ (t : MachineState) (nd : Node) (c : ExecCost) =>
      t.pc = 0x135c#64 ∧ t.getMem 4984#64 = BitVec.ofNat 64 (carryTarget l nd) ∧
      RegsPreserved preClob s t ∧ MemEqOutside preMem s t ∧ c.steps ≤ 18 ∧ c.cycles ≤ 18)
    (fun t res c₁ hP _ => ?_))).conseq (by unfold PRE_STEPS; omega) ?_
  · obtain ⟨hpcT, _, hx14, _, _, _, _, hx24, _, hregsT, hhighT, hnarrT, _, _, _⟩ := hP
    have hpcT' : t.pc = 0x2338#64 := by rw [hpcT]; decide
    -- blt s4, zero (taken: no target leaf)
    have ht20 : t.getReg .x20 = 0xffffffffffffffff#64 := by
      rw [hregsT .x20 (by decide), h1x20]; rfl
    have hstA := symRun_reloc tSymLf1 tIndepLf1 tcLf1 t hpcT' trivial
    set v1 := tSymLf1.res.st.toState t (tSymLf1.res.pc.eval t + (0x2338#64 - 0x1000#64)) with hv1d
    have hpcA : v1.pc = 0x2354#64 := by
      simp only [v1, SymState.toState_pc, tSymLf1.res, E.eval, CmpOp.eval, ht20,
        show BitVec.slt 0xffffffffffffffff#64 0#64 = true by decide, ↓reduceIte]
      decide
    have hrA : RegsPreserved [] t v1 := SymState.regsPreserved tPresLf1 t _
    have hmA : ∀ a, v1.getMem a = t.getMem a := SymState.memEq_of_nil tMemNilLf1 t _
    -- beq s8, s3 (taken: height 0)
    have hstB := symRun_reloc tSymLf2 tIndepLf2 tcLf2 v1 hpcA trivial
    set v2 := tSymLf2.res.st.toState v1 (tSymLf2.res.pc.eval v1 + (0x2354#64 - 0x1000#64)) with hv2d
    have hv1_24 : v1.getReg .x24 = 0#64 := (hrA .x24 (by simp)).trans hx24
    have hv1_19 : v1.getReg .x19 = 0#64 := by rw [hrA .x19 (by simp), hregsT .x19 (by decide), h1x19]
    have hpcB : v2.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 233) := by
      simp only [v2, SymState.toState_pc, tSymLf2.res, E.eval, CmpOp.eval, hv1_24, hv1_19, beq_self_eq_true,
        ↓reduceIte]
      decide
    have hrB : RegsPreserved [] v1 v2 := SymState.regsPreserved tPresLf2 v1 _
    have hmB : ∀ a, v2.getMem a = v1.getMem a := SymState.memEq_of_nil tMemNilLf2 v1 _
    have hv2x2 : v2.getReg .x2 = SEL_BASE - 48#64 := by
      rw [hrB .x2 (by simp), hrA .x2 (by simp), hregsT .x2 (by decide), h1x2]
    -- epilogue
    obtain ⟨e, hstE, hpcE, _, hex2, hex22, hex23, hex24, hex25, hrE, hmE⟩ :=
      BuildTree.hbtEpilogue_spec BuildTree.htBuildTreeLayout_sign SEL_BASE (by decide) (by decide) (by decide)
        v2 hpcB hv2x2
    have hfrT : ∀ a : Word, SEL_LO - 48 ≤ a.toNat → a.toNat < SEL_LO - 8 → v2.getMem a = s1.getMem a := by
      intro a h1 h2
      rw [hmB, hmA]
      exact hhighT a (Or.inr (by unfold SEL_LO at h1; omega)) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        unfold SEL_LO at h1 h2
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp only [SEL_BASE_toNat, SEL_LO]; omega))
    have hpcE' : e.pc = 0x2874#64 := by
      rw [hpcE, hfrT _ (by decide) (by decide), hfr0]; decide
    -- CONT
    have hstC := symRun_reloc tSymCt tIndepCt tcCt e hpcE' (by
      simp only [Result.obligs, tSymCt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] <;> decide)
    set f := tSymCt.res.st.toState e (tSymCt.res.pc.eval e + (0x2874#64 - 0x1000#64)) with hfd
    have hpcF : f.pc = 0x135c#64 := by simp only [f, SymState.toState_pc, tSymCt.res, E.eval]; decide
    have hrF : RegsPreserved [.x5, .x6] e f := SymState.regsPreserved tPresCt e _
    have hmF : ∀ a : Word, a ≠ 4984#64 → f.getMem a = e.getMem a := fun a ha => by
      simp [f, tSymCt.res, memEval, Addr.eval, E.eval, ha]
    have he14 : e.getReg .x14 = nodeLo0 (merkleNodeOf res.1) := by
      rw [hrE .x14 (by decide), hrB .x14 (by simp), hrA .x14 (by simp)]; exact hx14
    have he3 : e.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hrE .x3 (by decide), hrB .x3 (by simp), hrA .x3 (by simp), hregsT .x3 (by decide),
        hregs1 .x3 (by decide), hx3]
    have hcell : f.getMem 4984#64 = BitVec.ofNat 64 (carryTarget l (merkleNodeOf res.1)) := by
      have e1 : f.getMem 4984#64 = (e.getReg .x14 >>> (((5#64 : Word) - e.getReg .x3 +
          (if BitVec.ult (e.getReg .x3) 3#64 then 1#64 else 0#64)).toNat % 64)) &&& 255#64 := by
        rw [show f.getMem 4984#64 = memEval e tSymCt.res.st.mem 4984#64 from SymState.toState_getMem _ _ _ _]
        rfl
      rw [e1, he14, he3, sgOff l hl, chkWord_node]
    have hsteps : Steps signImage t (1 + 1 + 7 + 9) (1 + 1 + 7 + 9) f :=
      Steps.of_eq (((hstA.trans hstB).trans hstE).trans hstC) rfl rfl
    refine (SimRun.of_steps_val (merkleNodeOf res.1) hsteps).conseq (by omega) ?_
    rintro u nd c ⟨rfl, rfl, rfl⟩ _
    refine ⟨hpcF, hcell, ?_, ?_, by simp, by simp⟩
    · -- registers
      have hbig : RegsPreserved ([.x2, .x22, .x23, .x24, .x25] ++ preClob) s e :=
        (((hregs1.trans hregsT (c := [.x2, .x22, .x23, .x24, .x25] ++ preClob) (by decide) (by decide)).trans hrA
          (fun _ h => h) (by simp)).trans hrB (fun _ h => h) (by simp)).trans hrE (fun _ h => h) (by decide)
      have hbigF : RegsPreserved ([.x2, .x22, .x23, .x24, .x25] ++ preClob) s f :=
        hbig.trans hrF (fun _ h => h) (by decide)
      have hF : ∀ r, r ≠ .x5 → r ≠ .x6 → f.getReg r = e.getReg r := fun r h5 h6 =>
        hrF r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h5, h6⟩)
      intro r hr
      by_cases hsp5 : r ∈ ([.x2, .x22, .x23, .x24, .x25] : List Reg)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp5
        rcases hsp5 with rfl | rfl | rfl | rfl | rfl
        · rw [hF _ (by decide) (by decide), hex2, hsp]
        · rw [hF _ (by decide) (by decide), hex22, hfrT _ (by decide) (by decide), hfr8]
        · rw [hF _ (by decide) (by decide), hex23, hfrT _ (by decide) (by decide), hfr16]
        · rw [hF _ (by decide) (by decide), hex24, hfrT _ (by decide) (by decide), hfr24]
        · rw [hF _ (by decide) (by decide), hex25, hfrT _ (by decide) (by decide), hfr32]
      · exact hbigF r (fun hmem => by
          rcases List.mem_append.mp hmem with h | h
          · exact hsp5 h
          · exact hr h)
    · -- memory
      intro a ha
      have hne : a ≠ 4984#64 := fun heq => by
        have := ha (0x1378, 0x1380) (by simp [preMem]); rw [heq] at this; revert this; decide
      rw [hmF a hne, hmE, hmB, hmA]
      have hstk := ha (SEL_LO - 48, SEL_LO) (by simp [preMem])
      have hs1 : s1.getMem a = s.getMem a := hmem1 a (fun r hr => by simp at hr; subst hr; exact hstk)
      rw [← hs1]
      by_cases hn : 0x3000 ≤ a.toNat ∧ a.toNat < 0x46c0
      · exact hnarrT a hn.1 hn.2 (fun j hj => nomatch hj.1)
      · refine hhighT a (by omega) (fun r hr => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact ha _ (by simp [preMem])
        · exact ha _ (by simp [preMem])
        · exact ha _ (by simp [preMem])
        · exact ha _ (by simp [preMem])
        · simp only [SEL_BASE_toNat]; simp only at hstk; omega
  · rintro t nd c ⟨c', ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcs1, hcc1⟩, _,
      ⟨hpcT, hcell, hregs, hmem, hcs2, hcc2⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨hpcT, hcell, hregs, hmem, ?_, ?_⟩
    · simp only [ExecCost.add]; unfold PRE_STEPS; omega
    · simp only [ExecCost.add]; unfold PRE_CYCLES; omega

/-! ### 8. The layer tree call -/

/-- Postcondition of the layer's `ht_build_tree` call. -/
def TreePost (l _leaf sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node)
    (c : ExecCost) : Prop :=
  t.pc = 0x1474#64 ∧ (l < 3 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  (∀ ci < htL l, NarrAt t (chainIdxNat l (13 + htOthBase l) sI ci) (r.2.2.getD ci 0)) ∧
  (∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (r.2.1.getD h 0)) ∧
  RegsPreserved BuildTree.htBuildTreeClob u t ∧ MemEqOutside (treeMem l) u t ∧
  c.steps ≤ BuildTree.htBuildTreeMaxSteps (htHeight l) ∧ c.cycles ≤ BuildTree.htBuildTreeMaxCycles (htHeight l)

theorem htTree (sk : SecretKey) (msg : Message) (l tree leaf sI : Nat) (v : WotsDigits)
    (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hv : wotsValid l v) (u : MachineState) (hpc : u.pc = AutoLayout.SG_PC_ht_build_tree)
    (hstat : SignStatic sk msg u) (hx1 : u.getReg .x1 = 0x1474#64)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (htLayerSignM (skSeedOf sk) l tree leaf (htVf v)) (BuildTree.htBuildTreeMaxSteps (htHeight l))
      (fun t r c => TreePost l leaf sI u t r c) := by
  obtain ⟨hh1, hh2, _, _, _, _, hob, hab, habN, _⟩ := ht_cfg l hl
  have hsp := hstat.sp
  have hsI' : sI < htL l := hsI ▸ step1Idx_lt l v
  have hN : u.getMem (BuildTree.htNAddr l) = BitVec.ofNat 64 (htN l) := by
    have h := hstat.ht l hl
    simp only at h
    rw [← BuildTree.htNAddr_eq_table l hl]; exact h.2.2.2.2.2.2.2.2.2.2.1
  have hsp_al : (u.getReg .x2).toNat % 8 = 0 := by rw [hsp]; decide
  have hsp_lo : 0x6000 ≤ (u.getReg .x2).toNat - 48 := by rw [hsp]; decide
  have hsp_hi : (u.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [hsp]; decide
  have hvf : ∀ ci < htL l, htVf v ci ≤ htW l - 1 ∧
      (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci :=
    fun ci hci => ⟨htVf_le hv ci hci, by rw [hdig ci hci]; rfl⟩
  have hpc' : ∀ t : MachineState, t.pc = u.getReg .x1 &&& ~~~1#64 → t.pc = 0x1474#64 := fun t ht => by
    rw [ht, hx1]; decide
  by_cases hm : l < 3
  · have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    unfold htLayerSignM
    rw [if_pos hmg, BuildTree.treeTopM_eq_treeTopHM]
    refine (BuildTree.htBuildTreeMerged_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) l tree (htHeight l)
      (13 + htOthBase l) (141 + htAuthBase l) sI (some leaf) (some (htVf v)) hl (by omega) hh1 hh2
      (fun tl htl => by cases htl; exact hleaf) (fun tl htl => by cases htl; exact hpres) u hpc hsp_al hsp_lo
      hsp_hi hx8 hx9 hx18 hx19 hx20 hx21 hx26 hx27 hstat.seed.1 hstat.seed.2 hN
      (fun tl htl => ⟨hsI', hob, hab, habN, hctr, htVf v, rfl, hvf⟩)).conseq le_rfl ?_
    rintro t r c ⟨⟨hpcT, hch, _, hregs, hframe, htgt⟩, hcs, hcc⟩ _
    obtain ⟨hl1, hl2, hn1, hn2⟩ := htgt leaf rfl
    exact ⟨hpc' t hpcT, fun _ => hch, hl1, hl2, hn1, hn2, hregs, hbtFrame_memEq hl hsI' hsp hframe, hcs, hcc⟩
  · have hl3 : l = 3 := by omega
    have hmg : htMerged l = false := by unfold htMerged; simp [hm]
    unfold htLayerSignM
    rw [if_neg (by simp [hmg])]
    refine (SimRun.bind (BuildTree.htBuildTreeSkip_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) l tree
      (htHeight l) (13 + htOthBase l) (141 + htAuthBase l) sI leaf (htVf v) hl3 hh1 hh2 hleaf hpres u hpc hsp_al
      hsp_lo hsp_hi hx8 hx9 hx18 hx19 hx20 hx21 hx26 hx27 hstat.seed.1 hstat.seed.2 hN hsI' hob hab habN hctr hvf)
      (m₂ := 0)
      (P₂ := fun t₀ r₀ _ (t : MachineState) (r : (Node × Node) × List Node × List Node) (c : ExecCost) =>
        t = t₀ ∧ r = ((0, 0), r₀.1, r₀.2) ∧ c = ⟨0, 0, 0, 0⟩)
      (fun t₀ r₀ _ _ _ => by
        obtain ⟨auth, sv⟩ := r₀
        exact (SimRun.of_steps_val ((0, 0), auth, sv) (Steps.refl t₀)).conseq le_rfl
          (fun _ _ _ h _ => h))).conseq (by omega) ?_
    rintro t r c ⟨t₀, r₀, c₁, c₂, ⟨⟨hpcT, _, hregs, hframe, hl1, hl2, hn1, hn2⟩, hcs, hcc⟩, _,
      ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hpc' _ hpcT, fun h => absurd h hm, hl1, hl2, hn1, hn2, hregs, hbtFrame_memEq hl hsI' hsp hframe,
      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### 9. One layer -/

def LAYER_STEPS (l : Nat) : Nat :=
  PRE_STEPS + 73 + 481 * htMaxCtr l + BuildTree.htBuildTreeMaxSteps (htHeight l)
def LAYER_CYCLES (l : Nat) : Nat :=
  PRE_CYCLES + 73 + (566 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l + BuildTree.htBuildTreeMaxCycles (htHeight l)

/-- Registers the HT phase may change (`sp`, `s6..s9` are kept). -/
def htClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x26, .x27, .x28, .x29, .x30, .x31]

/-- What an accepted layer leaves behind (state after the loop tail). -/
def LayerOk (l remPos ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (t : MachineState) : Prop :=
  t.pc = (if l + 1 < 4 then 0x2808#64 else 0x1484#64) ∧ t.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧
  t.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧ (l + 1 < 4 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  ctr < htMaxCtr l ∧ t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 ctr ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  NarrAt t (8 + l) (r.2.2.getD (step1Idx l v) 0) ∧
  (∀ j < htL l - 1, NarrAt t (13 + htOthBase l + j) ((removeAt (step1Idx l v) r.2.2).getD j 0)) ∧
  (∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) ((carryClearAuth l r.2.1).getD h 0))

theorem memEq_layer {l : Nat} {r : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r s t)
    (hsub : ∀ x ∈ r, x ∈ layerMem l) : MemEqOutside (layerMem l) s t :=
  BgsOwnerBase.memEq_sub h fun x hx => ⟨x, hsub x hx, le_rfl, le_rfl⟩

def CORE_STEPS (l : Nat) : Nat := 73 + 481 * htMaxCtr l + BuildTree.htBuildTreeMaxSteps (htHeight l)
def CORE_CYCLES (l : Nat) : Nat :=
  73 + (566 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l + BuildTree.htBuildTreeMaxCycles (htHeight l)

theorem htLayerCore (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l) (tgt : Nat) (htg : tgt < 2 ^ CARRY_BITS)
    (s : MachineState)
    (hpc : s.pc = 0x135c#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos) (hch : BuildTree.ChildAt s cur.1 cur.2)
    (hcell : s.getMem 4984#64 = BitVec.ofNat 64 tgt) :
    SimRun signImage s (htCoreM (skSeedOf sk) l remPos cur tgt) (CORE_STEPS l)
      (fun t o c => c.steps ≤ CORE_STEPS l ∧ c.cycles ≤ CORE_CYCLES l ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2708#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  obtain ⟨hh1c, _, hL2c, _, _, _, hs8c, hobc, habNc, _, _, _, _, _, hpow⟩ := ht_cfg l hl
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have hleaf : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  obtain ⟨u1, hst1, hpc1, hregs1, hmem1, h1x8, h1x9, h1x18, h1x19, h1x20, h1x21, h1x26, h1x27, htail1⟩ :=
    htPre sk msg l remPos cur hl hrp37 s hpc hstat hx3 hx4 hch
  have hstat1 : SignStatic sk msg u1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1
    (by intro r hr; simp at hr; subst hr; simp [StaticFree, SEL_LO])
  have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  have h1x4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hregs1 .x4 (by decide)).trans hx4
  have hS := hwSearch sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) cur hl (by omega) tgt htg
    (htMaxCtr l) 0 u1 (htMaxCtr_pos l) (by omega) hpc1 hstat1 h1x3 h1x8 h1x9 h1x21 htail1
    (by rw [hmem1 _ (fun r hr => by simp at hr; subst hr; decide), hcell])
  unfold htCoreM
  refine (SimRun.steps_then hst1 (SimRun.bind hS (m₂ := 34 + BuildTree.htBuildTreeMaxSteps (htHeight l))
    (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
      (c : ExecCost) =>
      c.steps ≤ 34 + BuildTree.htBuildTreeMaxSteps (htHeight l) ∧
      c.cycles ≤ 34 + BuildTree.htBuildTreeMaxCycles (htHeight l) ∧
      RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
      match o with
      | none => t.pc = 0x2708#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun t found c₁ hP _ => ?_))).conseq (by unfold CORE_STEPS; omega) ?_
  · obtain ⟨_, _, hregsT, hmemT, hm⟩ := hP
    have hregs_sT : RegsPreserved htClob s t := hregs1.trans hregsT (by decide) (by decide)
    have hmem_sT : MemEqOutside (layerMem l) s t :=
      (memEq_layer (l := l) hmem1 (by intro x hx; simp at hx; subst hx; simp [layerMem])).trans
        (memEq_layer hmemT (by intro x hx; simp [layerMem, hx]))
    have htx3 : t.getReg .x3 = BitVec.ofNat 64 l := (hregsT .x3 (by decide)).trans h1x3
    rcases found with _ | ⟨ctr, v⟩
    · refine (SimRun.of_steps_val none (Steps.refl t)).conseq (by omega) ?_
      rintro u o c ⟨rfl, rfl, rfl⟩ _
      exact ⟨by simp, by simp, hregs_sT, hmem_sT, hm, htx3, (hregsT .x4 (by decide)).trans h1x4⟩
    · obtain ⟨hctr, hpcT, htx8, htx11, hv, hdig⟩ := hm
      have hstatT : SignStatic sk msg t :=
        hstat1.of_memEqOutside (hregsT .x2 (by decide)) hmemT staticFree_hwMem
      obtain ⟨u2, hst2, hpc2, hu2x1, hu2x8, hu2x9, hu2x21, hregs2, hmem2, hu2c48, hu2ctr⟩ :=
        hwOk sk msg l ctr (step1Idx l v) hl t hpcT hstatT htx3 htx8 htx11
      have hstat2 : SignStatic sk msg u2 :=
        hstatT.of_memEqOutside (hregs2 .x2 (by decide)) hmem2 (staticFree_okMem l hl)
      have hk : ∀ rg, rg ∉ hwClob → rg ∉ [Reg.x1, .x5, .x6, .x8, .x9, .x21] → u2.getReg rg = u1.getReg rg :=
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
      have hT := htTree sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (step1Idx l v) v hl hleaf
        hpres rfl hv u2 hpc2 hstat2 hu2x1 hu2x8 hu2x9 ((hk .x18 (by decide) (by decide)).trans h1x18)
        ((hk .x19 (by decide) (by decide)).trans h1x19) ((hk .x20 (by decide) (by decide)).trans h1x20) hu2x21
        ((hk .x26 (by decide) (by decide)).trans h1x26) ((hk .x27 (by decide) (by decide)).trans h1x27)
        hu2c48 hdig2
      refine (SimRun.steps_then hst2 (SimRun.bind hT (m₂ := 19)
        (P₂ := fun t3 r _ (t4 : MachineState)
          (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
          c.steps ≤ 19 ∧ c.cycles ≤ 19 ∧ o = some (ctr, v, r) ∧ LayerOk l remPos ctr v r t4 ∧
          RegsPreserved [.x3, .x4, .x5, .x6, .x7, .x28] t3 t4 ∧
          MemEqOutside [(0x3000 + 32 * (141 + htAuthBase l), 0x3000 + 32 * (141 + htAuthBase l) + 8)] t3 t4)
        (fun t3 r c3 hP3 _ => ?_))).conseq (by omega) ?_
      · obtain ⟨hpc3, hch3, hl1, hl2, hn1, hn2, hregs3, hmem3, _, _⟩ := hP3
        have hx3_3 : t3.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), htx3]
        have hx8_3 : t3.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) := by
          rw [hregs3 .x8 (by decide), hu2x8]
        have hn0 : NarrAt t3 (141 + htAuthBase l) (r.2.1.getD 0 0) := by
          have h := hn2 0 (by omega); rwa [Nat.add_zero] at h
        obtain ⟨t4, k4, hst4, hk4, hpc4, hx3_4, hx4_4, hregs4, hmem4, hna4⟩ :=
          htTail l hl (r.2.1.getD 0 0) t3 hpc3 hx3_3 hx8_3 hn0
        refine (SimRun.of_steps_val (some (ctr, v, r)) hst4).conseq hk4 ?_
        rintro t' o' c' ⟨rfl, rfl, rfl⟩ _
        have hsI := step1Idx_lt l v
        unfold N_NARR at habNc
        have keep4 : ∀ k nd, k < 141 + htAuthBase l ∨ 141 + htAuthBase l < k → k < 181 → NarrAt t3 k nd →
            NarrAt t' k nd := fun k nd hk hk2 h =>
          BgsOwnerBase.narrAt_keep (by unfold N_NARR; omega) hmem4
            (fun x hx => by simp at hx; subst hx; simp only; omega) h
        refine ⟨hk4, hk4, rfl, ⟨hpc4, hx3_4, ?_, fun h => childAt_keep (hch3 (by omega)) hmem4
            (fun x hx => by simp at hx; subst hx; simp only; omega), hctr, ?_, hl1,
          hl2, ?_, ?_, ?_⟩, hregs4, hmem4⟩
        · rw [hx4_4, hregs3 .x18 (by decide), hk .x18 (by decide) (by decide), h1x18]
        · rw [hmem4 _ (fun x hx => by
            simp at hx; subst hx; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), hmem3 _ ?_, hu2ctr]
          rw [bv_ofNat_toNat_of_lt (by omega)]
          exact treeMem_gap l _ (by omega) (by omega)
        · have h := hn1 (step1Idx l v) hsI
          unfold chainIdxNat at h
          rw [if_pos rfl] at h
          exact keep4 _ _ (by omega) (by omega) h
        · intro j hj
          exact keep4 _ _ (by omega) (by omega) (narr_removeAt hl2 hsI hn1 j hj)
        · intro h hh
          rw [getD_carryClearAuth]
          by_cases h0 : h = 0
          · subst h0; rw [if_pos rfl, Nat.add_zero]; exact hna4
          · rw [if_neg h0]; exact keep4 _ _ (by omega) (by omega) (hn2 h hh)
      · rintro t4 o c ⟨c', ⟨t3, r, c3, c4, ⟨_, _, _, _, _, _, hregs3, hmem3, hcs3, hcc3⟩, _,
          ⟨hcs4, hcc4, rfl, hok, hregs4, hmem4⟩, _, rfl⟩, _, rfl⟩ _
        refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, ?_, ?_, hok⟩
        · have r23 : RegsPreserved htClob t t3 := hregs2.trans hregs3 (by decide) (by decide)
          exact (hregs_sT.trans r23 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (by decide)
        · intro a ha
          rw [BgsOwnerBase.memEq_sub hmem4 (fun x hx => by
              simp at hx; subst hx
              exact ⟨narrRng (141 + htAuthBase l) (141 + htAuthBase l + htHeight l - 1), by simp [layerMem, treeMem],
                by simp [narrRng], by simp only [narrRng]; omega⟩) a ha,
            memEq_layer hmem3 (by intro x hx; simp [layerMem, hx]) a ha,
            memEq_layer hmem2 (by intro x hx; simp [layerMem, hx]) a ha, hmem_sT a ha]
  · rintro t o c ⟨c', ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨by simp only [ExecCost.add]; unfold CORE_STEPS; omega,
      by simp only [ExecCost.add]; unfold CORE_CYCLES; omega, hregs, hmem, hm⟩

theorem preMem_sub (l : Nat) : ∀ x ∈ preMem, ∃ y ∈ layerMem l, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [layerMem, treeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [layerMem, treeMem, hwMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1378, 0x1380), by simp [layerMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [layerMem, treeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a80), by simp [layerMem, treeMem], le_rfl, by decide⟩
  · exact ⟨(SEL_LO - 48, SEL_LO), by simp [layerMem, treeMem], le_rfl, le_rfl⟩

theorem staticFree_preMem : ∀ r ∈ preMem, StaticFree r := by
  intro r hr
  simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)

/-- One layer from the stub entry: sibling leaf, then search and tree. -/
theorem htLayer (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l) (s : MachineState)
    (hpc : s.pc = 0x2808#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos) (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (htLayerM (skSeedOf sk) l remPos cur) (LAYER_STEPS l)
      (fun t o c => c.steps ≤ LAYER_STEPS l ∧ c.cycles ≤ LAYER_CYCLES l ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2708#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have hP := preLeaf sk msg l remPos hl hrp37 hpres s hpc hstat hx3 hx4
  rw [htLayerM_eq]
  refine (SimRun.bind hP (m₂ := CORE_STEPS l)
    (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
      (c : ExecCost) =>
      c.steps ≤ CORE_STEPS l ∧ c.cycles ≤ CORE_CYCLES l ∧
      RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
      match o with
      | none => t.pc = 0x2708#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun t0 sibN c₀ hP0 _ => ?_)).conseq (by unfold LAYER_STEPS CORE_STEPS; omega) ?_
  · obtain ⟨hpc0, hcell0, hregs0, hmem0, _, _⟩ := hP0
    have hstat0 : SignStatic sk msg t0 :=
      hstat.of_memEqOutside (hregs0 .x2 (by decide)) hmem0 staticFree_preMem
    have hmemL : MemEqOutside (layerMem l) s t0 := BgsOwnerBase.memEq_sub hmem0 (preMem_sub l)
    have hC := htLayerCore sk msg pos l remPos cur hl hpos hrp (carryTarget l sibN) (carryTarget_lt l sibN) t0
      hpc0 hstat0 ((hregs0 .x3 (by decide)).trans hx3) ((hregs0 .x4 (by decide)).trans hx4)
      (childAt_keep hch hmem0 (fun r hr => by
        simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SEL_LO]; omega))) hcell0
    refine hC.conseq le_rfl ?_
    rintro t o c ⟨hcs, hcc, hregs, hmem, hm⟩ _
    refine ⟨hcs, hcc, (hregs0.mono (by decide)).trans hregs (fun _ h => h) (fun _ h => h), hmemL.trans hmem, ?_⟩
    rcases o with _ | ⟨ctr, v, r⟩
    · obtain ⟨h1, h2, h3⟩ := hm
      exact ⟨h1, h2, h3⟩
    · exact hm
  · rintro t o c ⟨t₁, a, c₁, c₂, ⟨_, _, _, _, hcs1, hcc1⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, rfl⟩ _
    refine ⟨by simp only [ExecCost.add]; unfold LAYER_STEPS; unfold CORE_STEPS at hcs2; omega,
      by simp only [ExecCost.add]; unfold LAYER_CYCLES; unfold CORE_CYCLES at hcc2; omega, hregs, hmem, hm⟩

/-! ### 10. The layer loop -/

/-- Everything the HT phase may write: scratch, `DIGITS`, `CTRS[1..6]`, the `ht_build_tree` stack frame, and the
    HT `NARR` slots `8..11`, `61..140`, `144..180`. -/
def htMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1388), (0x1600, 0x1740), (0x2800, 0x2980),
   (0x2a00, 0x2a80), (SEL_LO - 48, SEL_LO), narrRng 8 11, narrRng 61 140, narrRng 144 180]

theorem staticFree_htMem : ∀ r ∈ htMem, StaticFree r := by
  intro r hr
  simp only [htMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [StaticFree, SEL_LO]; omega)

theorem layerMem_sub (l : Nat) (hl : l < 4) : ∀ x ∈ layerMem l, ∃ y ∈ htMem, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  interval_cases l <;> decide

theorem layerMem_disj (l : Nat) (hl : l < 4) (k : Nat)
    (hk : k < 8 + l ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) :
    ∀ r ∈ layerMem l, r.2 ≤ 0x3000 + 32 * k ∨ 0x3000 + 32 * k + 24 ≤ r.1 := by
  obtain ⟨hh1, _, hL2, _, hob48, hab3, _, _, habN, hstepO, hstepA, _, hob128, hab40, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  intro r hr
  simp only [layerMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SEL_LO]; omega)

theorem layerMem_ctrs (l j : Nat) (hl : l < 4) (hj : j < 4) (hjl : j ≠ l) :
    ∀ r ∈ layerMem l, 0x1350 + 8 * (1 + j) < r.1 ∨ r.2 ≤ 0x1350 + 8 * (1 + j) := by
  intro r hr
  simp only [layerMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SEL_LO]; omega)

/-- Loop invariant at `sign_ht_loop` (layer `l < 4`) or at `call pack_sig` (`l = 4`). -/
structure HtInv (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState) : Prop where
  pc : s.pc = if l < 4 then 0x2808#64 else 0x1484#64
  st : SignStatic sk msg s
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

theorem HtInv.step {sk : SecretKey} {msg : Message} {pos l remPos : Nat} {cur : Node × Node}
    {s1s oths auths : List Node} {ctrs : List Nat} {s t : MachineState} (hl : l < 4) (ctr : Nat)
    (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (hinv : HtInv sk msg pos l remPos cur s1s oths auths ctrs s) (hstat : SignStatic sk msg t)
    (hmem : MemEqOutside (layerMem l) s t) (hok : LayerOk l remPos ctr v r t) :
    HtInv sk msg pos (l + 1) (remPos / 2 ^ htHeight l) r.1 (s1s ++ [r.2.2.getD (step1Idx l v) 0])
      (oths ++ removeAt (step1Idx l v) r.2.2) (auths ++ carryClearAuth l r.2.1) (ctr :: ctrs) t := by
  obtain ⟨hpcT, hx3T, hx4T, hchT, hctrT, hctrsT, hl1, hl2, hn8, hnO, hnA⟩ := hok
  obtain ⟨hh1, _, hL2, _, hob48, hab3, _, _, habN, hstepO, hstepA, hstepB, _, _, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  have hsI := step1Idx_lt l v
  have hrlen : (removeAt (step1Idx l v) r.2.2).length = htL l - 1 := by
    rw [length_removeAt _ _ (by omega), hl2]
  have keep : ∀ k nd, (k < 8 + l ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) →
      NarrAt s k nd → NarrAt t k nd := fun k nd hk h =>
    BgsOwnerBase.narrAt_keep (by unfold N_NARR; omega) hmem (layerMem_disj l hl k hk) h
  refine ⟨hpcT, hstat, hx3T, hx4T, ?_, hchT, by simp [hinv.len1], ?_, ?_, by simp [hinv.len4], ?_, ?_, ?_, ?_⟩
  · rw [hinv.rp, Nat.div_div_eq_div_mul, ← Nat.pow_add, hstepB]
  · rw [List.length_append, hinv.len2, hrlen]; omega
  · rw [List.length_append, hinv.len3, length_carryClearAuth, hl1]; omega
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
      have := layerMem_ctrs l j hl (by omega) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact this
    · rw [getD_app_right' _ _ _ _ (by rw [hrl]; omega), hrl, show j - l = 0 by omega, show j = l by omega]
      exact ⟨hctrsT, hctrT⟩

/-- Outcome of the HT phase (relative to its entry state `s`). -/
def HtPost (sk : SecretKey) (msg : Message) (pos : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) : Prop :=
  SignStatic sk msg t ∧ MemEqOutside htMem s t ∧ RegsPreserved htClob s t ∧
  match res with
  | Sum.inl l => t.pc = AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
      t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x1484#64 ∧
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

theorem htLoop (sk : SecretKey) (msg : Message) (pos : Nat) (hpos : pos < POS_LIMIT) (s0 : MachineState) :
    ∀ (rem : Nat), rem ≤ D_LAYERS → ∀ (remPos : Nat) (cur : Node × Node) (s1s oths auths : List Node)
      (ctrs : List Nat) (s : MachineState),
      HtInv sk msg pos (D_LAYERS - rem) remPos cur s1s oths auths ctrs s →
      MemEqOutside htMem s0 s → RegsPreserved htClob s0 s →
      SimRun signImage s (signHtLoopE (skSeedOf sk) rem remPos cur s1s oths auths ctrs) (htStepsRem rem)
        (fun t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧ c.cycles ≤ htCyclesRem rem) := by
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
    have hpc : s.pc = 0x2808#64 := by rw [hinv.pc, if_pos hl]
    have hL := htLayer sk msg pos (D_LAYERS - (rem + 1)) remPos cur hl hpos hinv.rp s hpc hinv.st hinv.gp hinv.tp
      (hinv.child hl)
    refine (SimRun.bind hL (m₂ := htStepsRem rem)
      (P₂ := fun _ _ _ t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧
        c.cycles ≤ htCyclesRem rem)
      (fun t o c₁ hP _ => ?_)).conseq (by simp only [htStepsRem]; omega) ?_
    · obtain ⟨_, _, hregsL, hmemL, hm⟩ := hP
      have hmemH : MemEqOutside htMem s t := BgsOwnerBase.memEq_sub hmemL (layerMem_sub _ hl)
      have hmem0t : MemEqOutside htMem s0 t := hmem0.trans hmemH
      have hregs0t : RegsPreserved htClob s0 t := hregs0.trans hregsL (fun _ h => h) (fun _ h => h)
      have hstatT : SignStatic sk msg t :=
        hinv.st.of_memEqOutside (hregsL .x2 (by decide)) hmemH staticFree_htMem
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

/-! ### 11. The HT phase -/

/-- `CTRS[1 + l]` in the `TablesAndCtrs` spelling. -/
theorem ctrs_cell (l : Nat) : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l)) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]

def HT_STEPS : Nat := 2 + htStepsRem D_LAYERS
def HT_CYCLES : Nat := 2 + htCyclesRem D_LAYERS

/-- **HT phase of `_start`** (`signCode[214..289)`): from `li gp, 0` (`pc = 0x1358`, the end of the forest phase,
    `tp = pos`, the merged forest children `cur` in `CHILD`) the machine lockstep-simulates
    `signHtLoopE (skSeedOf sk) 4 pos cur [] [] [] []`. A failing layer `l` ends at `memo_reject` with `gp = l`,
    `tp = memoIdx l pos`; success ends at `call pack_sig` (`0x1484`) with the `4 + 80 + 37` HT nodes in `NARR` and the
    four HT counters in `CTRS[1..4]`. `SignStatic` is kept; memory changes only inside `htMem`, registers only
    inside `htClob`. -/
theorem ht_spec (sk : SecretKey) (msg : Message) (pos : Nat) (cur : Node × Node) (hpos : pos < POS_LIMIT)
    (s : MachineState) (hpc : s.pc = 0x1358#64) (hstat : SignStatic sk msg s)
    (htp : s.getReg .x4 = BitVec.ofNat 64 pos) (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (signHtLoopE (skSeedOf sk) D_LAYERS pos cur [] [] [] []) HT_STEPS
      (fun t res c => HtPost sk msg pos s t res ∧ c.steps ≤ HT_STEPS ∧ c.cycles ≤ HT_CYCLES) := by
  have hst0 := symRun_reloc tSymLi tIndepLi tcLi s hpc trivial
  set s0 := tSymLi.res.st.toState s (tSymLi.res.pc.eval s + (0x1358#64 - 0x1000#64))
  have hpc0 : s0.pc = 0x2804#64 := by simp only [s0, SymState.toState_pc, tSymLi.res, E.eval]; decide
  have hregs0 : RegsPreserved [.x3] s s0 := SymState.regsPreserved tPresLi s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilLi s _
  have hst1 := symRun_reloc tSymL0 tIndepL0 tcL0 s0 hpc0 trivial
  set s1 := tSymL0.res.st.toState s0 (tSymL0.res.pc.eval s0 + (0x2804#64 - 0x1000#64))
  have hst : Steps signImage s 2 2 s1 := Steps.of_eq (hst0.trans hst1) rfl rfl
  have hregs1 : RegsPreserved [.x3] s s1 :=
    hregs0.trans (SymState.regsPreserved tPresL0 s0 _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil tMemNilL0 s0 _ a).trans (hmem0 a)
  have hinv : HtInv sk msg pos (D_LAYERS - D_LAYERS) pos cur [] [] [] [] s1 := by
    rw [show D_LAYERS - D_LAYERS = 0 from rfl]
    refine ⟨?_, hstat.of_memEqOutside (ranges := []) (hregs1 .x2 (by decide)) (fun a _ => hmem1 a) (by simp), ?_,
      (hregs1 .x4 (by decide)).trans htp, by simp [htBitOffset], fun _ => BuildTree.ChildAt.of_eq hch hmem1,
      rfl, rfl, rfl, rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by decide +revert),
      fun j hj => absurd hj (by decide +revert), fun j hj => absurd hj (by omega)⟩
    · simp only [s1, SymState.toState_pc, tSymL0.res, E.eval]; decide
    · simp [s1, tSymL0.res, RegFile.get, E.eval]
  have hL := htLoop sk msg pos hpos s D_LAYERS le_rfl pos cur [] [] [] [] s1 hinv (fun a _ => hmem1 a)
    (hregs1.mono (by decide))
  refine (SimRun.steps_then hst hL).conseq (le_of_eq rfl) ?_
  rintro t res c ⟨c', ⟨hpost, hcs, hcc⟩, _, rfl⟩ _
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add, HT_STEPS]; omega
  · simp only [ExecCost.add, HT_CYCLES]; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignHt
