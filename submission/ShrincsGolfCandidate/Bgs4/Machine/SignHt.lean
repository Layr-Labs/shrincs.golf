import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSkip
import ShrincsGolfCandidate.Bgs4.GateCarryFacts

/-!
# `S = 2,876 B` WOTS-carry signer: the hypertree phase of `_start` (`SignHt.lean`)

`signCode[227..304)` (`0x138c..0x14c0`):

- word `227` `li gp, 0`;
- `sign_ht_loop` (word `228`): `HT_PARAMS[gp]` (`s3 = h`, `s10 = L`, `s11 = w - 1`, `s5 = radix`), `s4 = leaf`,
  `s2 = tree`, `HBUF w1..w7 ← tree, lo128(CHILD[0]), lo128(CHILD[1]), 0, 0`, `s1 = w0` base, then (word `266`)
  `j pstub`;
- `pstub` (words `1683..1711`, `0x2a4c`): the WOTS-carry pattern of layer `gp` from the carry target
  `x = TBL[8][(pos >> 36) ^ 1].lo0` (`Scheme.wcTgt`): `PAT[0] ← (x >> wOff) << (64 - wX)`,
  `PAT[2] ← (x >> wOff >> wX) & 255` (`0x1100`, `0x1108`), `s0 = 0`, `j sign_hwots_loop`;
- `sign_hwots_loop` (word `267`): `w0 ← s1 | s0 << 24`, `ecall` (`H_wots`), `call wcx` (word `278`), `bnez a0, ok`,
  `s0 += 1`, `blt s0, s5, loop`, `j memo_reject`;
- `wcx` (words `1712..1720`, `0x2ac0`): `HOUT[0] ^= PAT[0]`, `HOUT[2] ^= PAT[2]`, tail-call `decode_wots`, so the
  answer is decoded as `decodeHWotsX l x ans = decodeHWots l (ans ^^^ wotsPat l x)`;
- `sign_hwots_ok` (word `283..299`): `CTRS[6] ← step1Idx`, `CTRS[1 + gp] ← ctr mod 1208151` (inline
  `lui t1, 0x127; addi t1, t1, -169; remu s0, s0, t1`; the counters are below `htMaxCtr l ≤ htWireRadix l`, so this
  stores `ctr % htWireRadix l = ctr`), `s5 = OB`, `s0 = AB`, `s1 = gp`, `call gtree` (word `299`), `tp ← s2`,
  `gp += 1`, `blt gp, 4, sign_ht_loop`; falls through to `call pack_sig` (word `304`).

Gate carry (layer `3` reads the top table `TBL`, `GcTable.TblAt`):
- `gtree` (sign words `1556..1583`, `0x2850`): layers `0..2` tail-call `ht_build_tree` (`treeTopM`); layer `3` copies
  `topAuthOf tbl leaf` into `NARR[AB..AB + 8]` (`gcp` loop, words `1560..1580`), calls `gl3` (`1584..1593`: the
  `ht_build_tree` prologue with `s6 = leaf`, `s3 = 0`, entering `hbt_leaf_loop`), so the target leaf runs `leafSkipM`
  (`BuildTree.hbtLeafSkip_spec`), exits through `hbt_tree_done` (height `0`) and the epilogue to the trailer
  `li s3, 9; j 0x14b0` (`htLayerSignG`).

Main result: `ht_specG` (lockstep against `Scheme.signHtLoopEG … tbl (wcTgt tbl pos) 4 pos cur [] [] [] []`, given
`TblAt s tbl`).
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
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slices and blocks -/

/-- `signCode[i, i + n)`. -/
def hb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block tSymLi := symRun {} (hb 227 1) 0x1000#64 4
shrincs_block tSymPre := symRun {} (hb 228 39) 0x1000#64 50
shrincs_block tSymW := symRun {} (hb 267 9) 0x1000#64 14
shrincs_block tSymMv := symRun {} (hb 277 1) 0x1000#64 4
shrincs_block tSymBr := symRun {} (hb 279 1) 0x1000#64 4
shrincs_block tSymNx := symRun {} (hb 280 2) 0x1000#64 6
shrincs_block tSymJ := symRun {} (hb 282 1) 0x1000#64 4
shrincs_block tSymOk1 := symRun {} (hb 283 9) 0x1000#64 16
shrincs_block tSymOk2 := symRun {} (hb 292 7) 0x1000#64 16
shrincs_block tSymPost := symRun {} (hb 300 4) 0x1000#64 8

theorem tIndepLi : allPcIndep (hb 227 1) = true := rfl
theorem tIndepPre : allPcIndep (hb 228 39) = true := rfl
theorem tIndepW : allPcIndep (hb 267 9) = true := rfl
theorem tIndepMv : allPcIndep (hb 277 1) = true := rfl
theorem tIndepBr : allPcIndep (hb 279 1) = true := rfl
theorem tIndepNx : allPcIndep (hb 280 2) = true := rfl
theorem tIndepJ : allPcIndep (hb 282 1) = true := rfl
theorem tIndepOk1 : allPcIndep (hb 283 9) = true := rfl
theorem tIndepOk2 : allPcIndep (hb 292 7) = true := rfl
theorem tIndepPost : allPcIndep (hb 300 4) = true := rfl

theorem tPresLi : regFilePreserved [.x3] tSymLi.res.st.regs = true := rfl
theorem tPresPre : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27, .x28]
    tSymPre.res.st.regs = true := rfl
theorem tPresW : regFilePreserved [.x5, .x6, .x10, .x11, .x12] tSymW.res.st.regs = true := rfl
theorem tPresMv : regFilePreserved [.x10] tSymMv.res.st.regs = true := rfl
theorem tPresBr : regFilePreserved [] tSymBr.res.st.regs = true := rfl
theorem tPresNx : regFilePreserved [.x8] tSymNx.res.st.regs = true := rfl
theorem tPresJ : regFilePreserved [] tSymJ.res.st.regs = true := rfl
theorem tPresOk1 : regFilePreserved [.x5, .x6, .x8] tSymOk1.res.st.regs = true := rfl
theorem tPresOk2 : regFilePreserved [.x5, .x6, .x8, .x9, .x21] tSymOk2.res.st.regs = true := rfl
theorem tPresPost : regFilePreserved [.x3, .x4, .x5] tSymPost.res.st.regs = true := rfl

theorem tMemNilLi : tSymLi.res.st.mem = [] := rfl
theorem tMemNilMv : tSymMv.res.st.mem = [] := rfl
theorem tMemNilBr : tSymBr.res.st.mem = [] := rfl
theorem tMemNilNx : tSymNx.res.st.mem = [] := rfl
theorem tMemNilJ : tSymJ.res.st.mem = [] := rfl
theorem tMemNilOk2 : tSymOk2.res.st.mem = [] := rfl
theorem tMemNilPost : tSymPost.res.st.mem = [] := rfl

theorem tcLi : CodeAt signImage 0x138c#64 (hb 227 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre : CodeAt signImage 0x1390#64 (hb 228 39) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcW : CodeAt signImage 0x142c#64 (hb 267 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcEcall : CodeAt signImage 0x1450#64 (hb 276 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcMv : CodeAt signImage 0x1454#64 (hb 277 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCdw : CodeAt signImage 0x1458#64 (hb 278 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr : CodeAt signImage 0x145c#64 (hb 279 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcNx : CodeAt signImage 0x1460#64 (hb 280 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJ : CodeAt signImage 0x1468#64 (hb 282 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk1 : CodeAt signImage 0x146c#64 (hb 283 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk2 : CodeAt signImage 0x1490#64 (hb 292 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCbt : CodeAt signImage 0x14ac#64 (hb 299 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPost : CodeAt signImage 0x14b0#64 (hb 300 4) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-! #### WOTS carry: the pattern stub `pstub` (`1683..1711`) and the answer stub `wcx` (`1712..1720`) -/

shrincs_block tSymPa := symRun {} (hb 1683 5) 0x1000#64 8
shrincs_block tSymPb := symRun {} (hb 1688 7) 0x1000#64 10
shrincs_block tSymPc := symRun {} (hb 1695 6) 0x1000#64 10
shrincs_block tSymPd := symRun {} (hb 1701 11) 0x1000#64 16
shrincs_block tSymXst := symRun {} (hb 1712 9) 0x1000#64 14

theorem tIndepPa : allPcIndep (hb 1683 5) = true := rfl
theorem tIndepPb : allPcIndep (hb 1688 7) = true := rfl
theorem tIndepPc : allPcIndep (hb 1695 6) = true := rfl
theorem tIndepPd : allPcIndep (hb 1701 11) = true := rfl
theorem tIndepXst : allPcIndep (hb 1712 9) = true := rfl
theorem tPresPa : regFilePreserved [.x5, .x6] tSymPa.res.st.regs = true := rfl
theorem tPresPb : regFilePreserved [.x7, .x28, .x29] tSymPb.res.st.regs = true := rfl
theorem tPresPc : regFilePreserved [.x5, .x7, .x30] tSymPc.res.st.regs = true := rfl
theorem tPresPd : regFilePreserved [.x7, .x8, .x28, .x29, .x31] tSymPd.res.st.regs = true := rfl
theorem tPresXst : regFilePreserved [.x28, .x29, .x30, .x31] tSymXst.res.st.regs = true := rfl
theorem tMemNilPa : tSymPa.res.st.mem = [] := rfl
theorem tMemNilPb : tSymPb.res.st.mem = [] := rfl
theorem tMemNilPc : tSymPc.res.st.mem = [] := rfl
theorem tcPa : CodeAt signImage 0x2a4c#64 (hb 1683 5) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPb : CodeAt signImage 0x2a60#64 (hb 1688 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPc : CodeAt signImage 0x2a7c#64 (hb 1695 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPd : CodeAt signImage 0x2a94#64 (hb 1701 11) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcXst : CodeAt signImage 0x2ac0#64 (hb 1712 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl


/-! #### Gate carry: the layer-`3` stubs (`gtree` `1556..1583`, `gl3` `1584..1593`) -/

shrincs_block tSymGtA := symRun {} (hb 1556 2) 0x1000#64 4
shrincs_block tSymGtB := symRun {} (hb 1558 2) 0x1000#64 4
shrincs_block tSymGcp := symRun {} (hb 1560 21) 0x1000#64 30
shrincs_block tSymTrl := symRun {} (hb 1582 2) 0x1000#64 4
shrincs_block tSymGl3 := symRun {} (hb 1584 10) 0x1000#64 14

theorem tIndepGtA : allPcIndep (hb 1556 2) = true := rfl
theorem tIndepGtB : allPcIndep (hb 1558 2) = true := rfl
theorem tIndepGcp : allPcIndep (hb 1560 21) = true := rfl
theorem tIndepTrl : allPcIndep (hb 1582 2) = true := rfl
theorem tIndepGl3 : allPcIndep (hb 1584 10) = true := rfl

theorem tPresGtA : regFilePreserved [.x5] tSymGtA.res.st.regs = true := rfl
theorem tPresGtB : regFilePreserved [.x7, .x28] tSymGtB.res.st.regs = true := rfl
theorem tPresGcp : regFilePreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28] tSymGcp.res.st.regs = true := rfl
theorem tPresTrl : regFilePreserved [.x19] tSymTrl.res.st.regs = true := rfl
theorem tPresGl3 : regFilePreserved [.x2, .x17, .x19, .x22] tSymGl3.res.st.regs = true := rfl

theorem tMemNilGtA : tSymGtA.res.st.mem = [] := rfl
theorem tMemNilGtB : tSymGtB.res.st.mem = [] := rfl
theorem tMemNilTrl : tSymTrl.res.st.mem = [] := rfl

theorem tcGtA : CodeAt signImage 0x2850#64 (hb 1556 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGtB : CodeAt signImage 0x2858#64 (hb 1558 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGcp : CodeAt signImage 0x2860#64 (hb 1560 21) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGcall : CodeAt signImage 0x28b4#64 (hb 1581 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcTrl : CodeAt signImage 0x28b8#64 (hb 1582 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGl3 : CodeAt signImage 0x28c0#64 (hb 1584 10) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_htLoop : AutoLayout.SG_PC_sign_ht_loop = 0x1390#64 := rfl
theorem pc_hwLoop : AutoLayout.SG_PC_sign_hwots_loop = 0x142c#64 := rfl
theorem pc_hwOk : AutoLayout.SG_PC_sign_hwots_ok = 0x146c#64 := rfl
theorem pc_memoReject : AutoLayout.SG_PC_memo_reject = 0x2710#64 := rfl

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
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11336#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11368#64) = BitVec.ofNat 64 (139 + htAuthBase l) := by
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

/-! #### Gate carry: the top table `TBL = [0x20000, 0x28000)` -/

theorem two_pow_9sub_le (k : Nat) : 2 ^ (9 - k) ≤ 512 :=
  le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le 9 k)) (by decide)

theorem tblW_toNat (k j off : Nat) (hj : j < 2 ^ (9 - k)) (hoff : off < 32) :
    (GcTable.tblW k j off).toNat = 0x20000 + 32 * (2 ^ (9 - k) + j) + off := by
  have h := two_pow_9sub_le k
  unfold GcTable.tblW GcTable.TBL_BASE
  rw [bv_ofNat_toNat_of_lt (by omega)]

/-- The table survives any write footprint that avoids `[0x20000, 0x28000)`. -/
theorem tblAt_of_memEq {s t : MachineState} {tbl : Nat → Nat → BitVec 256} {ranges : List (Nat × Nat)}
    (h : GcTable.TblAt s tbl) (hm : MemEqOutside ranges s t)
    (hr : ∀ r ∈ ranges, r.2 ≤ 0x20000 ∨ 0x28000 ≤ r.1) : GcTable.TblAt t tbl :=
  GcTable.TblAt.of_memEqOutside h hm hr

theorem not_mem_of_sub {r : Reg} {l1 l2 : List Reg} (h : r ∉ l2) (hsub : ∀ x ∈ l1, x ∈ l2) : r ∉ l1 :=
  fun h1 => h (hsub r h1)

theorem bv_sh5 : (5#64 : Word).toNat % 64 = 5 := rfl

/-- `gcp` load address: `((512 >> k) + (t3 ^ 1)) << 5 + 0x20000 + off` is `TBL` node `(k, t3 ^ 1)`. -/
theorem gcp_ld (k j c off : Nat) (hk : k < 9) (hc : c = 131072 + off) :
    (512#64 >>> ((BitVec.ofNat 64 k).toNat % 64) + (BitVec.ofNat 64 j ^^^ 1#64)) <<< ((5#64 : Word).toNat % 64) +
      BitVec.ofNat 64 c = GcTable.tblW k (j ^^^ 1) off := by
  subst hc
  have hk' : (BitVec.ofNat 64 k).toNat % 64 = k := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have h512 : 512 / 2 ^ k = 2 ^ (9 - k) := by
    rw [show (512 : Nat) = 2 ^ 9 from rfl, Nat.pow_div (by omega) (by decide)]
  rw [hk', show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_shr (by decide), h512,
    BuildTree.bv_ofNat_xor_one, bv_ofNat_add, bv_sh5, bv_ofNat_shl, bv_ofNat_add]
  unfold GcTable.tblW GcTable.TBL_BASE; congr 1; omega

/-- `gcp` store address: `((s0 + t2) << 5) + 0x3000 + off` is `NARR[s0 + t2]` word `off`. -/
theorem gcp_st (ab k c off : Nat) (hc : c = 12288 + off) :
    (BitVec.ofNat 64 ab + BitVec.ofNat 64 k) <<< ((5#64 : Word).toNat % 64) + BitVec.ofNat 64 c =
      narrW (ab + k) off := by
  subst hc
  rw [bv_ofNat_add, bv_sh5, bv_ofNat_shl, bv_ofNat_add]
  unfold narrW; congr 1; omega

theorem xor_one_lt_pow {a m : Nat} (ha : a < 2 ^ m) (hm : 1 ≤ m) : a ^^^ 1 < 2 ^ m :=
  Nat.xor_lt_two_pow ha (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm))

/-- The top-tree index of the level-`k` sibling of leaf `tl < 512` is below `2^(9-k)`. -/
theorem topSib_lt (tl k : Nat) (htl : tl < 512) (hk : k < 9) : (tl / 2 ^ k) ^^^ 1 < 2 ^ (9 - k) := by
  apply xor_one_lt_pow _ (by omega)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, show 9 - k + k = 9 by omega]; exact htl

theorem topAuthOf_getD' (tbl : Nat → Nat → BitVec 256) (tl h : Nat) (hh : h < 9) :
    (topAuthOf tbl tl).getD h 0 = merkleNodeOf (tbl h ((tl / 2 ^ h) ^^^ 1)) := by
  have hlen : h < (topAuthOf tbl tl).length := by rw [topAuthOf_length]; exact hh
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some, topAuthOf_getElem]

/-- A footprint above `NARR` leaves every `NARR` slot alone. -/
theorem narrAt_of_memEq_hi {s t : MachineState} {j : Nat} {nd : Node} {ranges : List (Nat × Nat)}
    (hj : j < N_NARR) (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, 0x46c0 ≤ r.1) (h : NarrAt s j nd) :
    NarrAt t j nd := by
  have go : ∀ k, k < 24 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk => by
    apply hm
    intro rng hrng
    have := hr rng hrng
    rw [@narrW_toNat j k hj (by omega)]
    unfold N_NARR at hj; left; omega
  exact ⟨(go 0 (by omega)).trans h.1, (go 8 (by omega)).trans h.2.1, (go 16 (by omega)).trans h.2.2⟩

/-! ### 3. The ideal layer body (gate carry) -/

/-- One HT layer of `signHtLoopEG` (counter search, then the layer tree with the top table), without the
    recursive call. -/
def htLayerMG (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (x : BitVec 64) (l remPos : Nat)
    (cur : Node × Node) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let found ← searchLoop (fun c => wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur.1 cur.2)
    (decodeHWotsX l x) (htMaxCtr l) 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← htLayerSignG skSeed tbl l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htVf vHt)
      pure (some (ctrL, vHt, r))

theorem signHtLoopEG_succ (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (x : BitVec 64) (rem remPos : Nat)
    (cur : Node × Node) (s1s oths auths : List Node) (ctrs : List Nat) :
    signHtLoopEG skSeed tbl x (rem + 1) remPos cur s1s oths auths ctrs =
      (htLayerMG skSeed tbl x (D_LAYERS - (rem + 1)) remPos cur >>= fun o =>
        match o with
        | none => pure (Sum.inl (D_LAYERS - (rem + 1)))
        | some (ctrL, vHt, r) =>
            signHtLoopEG skSeed tbl x rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) r.1
              (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
              (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) r.2.2)
              (auths ++ r.2.1) (ctrL :: ctrs)) := by
  simp only [signHtLoopEG, htLayerMG, bind_assoc]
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

/-- The layer's WOTS-carry pattern words `PAT[0]` / `PAT[2]` (`0x1100` / `0x1108`, written by `pstub`): the first and
    third answer words of `wotsPat l x` (its second and fourth words are zero, `wotsPat_w1` / `wotsPat_w3`). -/
def PatAt (s : MachineState) (l : Nat) (x : BitVec 64) : Prop :=
  s.getMem 4352#64 = (WotsCarry.wotsPat l x).extractLsb' 0 64 ∧
  s.getMem 4360#64 = (WotsCarry.wotsPat l x).extractLsb' 128 64

theorem PatAt.of_memEq {s t : MachineState} {l : Nat} {x : BitVec 64} (h : PatAt s l x)
    (hm : MemEqOutside hwMem s t) : PatAt t l x := by
  have k : ∀ a : Word, 0x1008 ≤ a.toNat → a.toNat < 0x1200 → t.getMem a = s.getMem a := by
    intro a h1 h2
    apply hm a
    intro r hr
    simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (dsimp only; omega)
  exact ⟨(k _ (by decide) (by decide)).trans h.1, (k _ (by decide) (by decide)).trans h.2⟩

theorem extractLsb'_xor64 (a b : BitVec 256) (k : Nat) :
    (a ^^^ b).extractLsb' k 64 = a.extractLsb' k 64 ^^^ b.extractLsb' k 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]

theorem wotsPat_w1 (l : Nat) (x : BitVec 64) : (WotsCarry.wotsPat l x).extractLsb' 64 64 = 0#64 := by
  have hx := WotsCarry.wX_le l; have hy := WotsCarry.wY_le l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', WotsCarry.wotsPat_getLsbD, decide_eq_false (show ¬ (64 - WotsCarry.wX l ≤ 64 + i ∧
    64 + i < 64) by omega), decide_eq_false (show ¬ (136 - WotsCarry.wY l ≤ 64 + i ∧ 64 + i < 136) by omega)]
  simp

theorem wotsPat_w0 (l : Nat) (x : BitVec 64) :
    (WotsCarry.wotsPat l x).extractLsb' 0 64 = (x >>> WotsCarry.wOff l) <<< (64 - WotsCarry.wX l) := by
  have hx := WotsCarry.wX_le l; have hx1 := WotsCarry.wX_pos l; have hy := WotsCarry.wY_le l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', WotsCarry.wotsPat_getLsbD, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    Nat.zero_add, decide_eq_false (show ¬ (136 - WotsCarry.wY l ≤ i ∧ i < 136) by omega)]
  by_cases h : 64 - WotsCarry.wX l ≤ i
  · rw [decide_eq_true (show 64 - WotsCarry.wX l ≤ i ∧ i < 64 from ⟨h, hi⟩),
      decide_eq_false (show ¬ i < 64 - WotsCarry.wX l by omega), decide_eq_true hi]
    simp
  · rw [decide_eq_false (show ¬ (64 - WotsCarry.wX l ≤ i ∧ i < 64) by omega),
      decide_eq_true (show i < 64 - WotsCarry.wX l by omega)]
    simp

theorem bv255_getLsbD {i : Nat} (hi : i < 64) : (255#64 : Word).getLsbD i = decide (i < 8) := by
  rw [show (255#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and]

theorem wotsPat_w2 (l : Nat) (x : BitVec 64) :
    (WotsCarry.wotsPat l x).extractLsb' 128 64 = ((x >>> WotsCarry.wOff l) >>> WotsCarry.wX l) &&& 255#64 := by
  have hx := WotsCarry.wX_le l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', WotsCarry.wotsPat_getLsbD, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ushiftRight, bv255_getLsbD hi,
    decide_eq_false (show ¬ (64 - WotsCarry.wX l ≤ 128 + i ∧ 128 + i < 64) by omega), Bool.false_and, Bool.false_or]
  unfold WotsCarry.wY
  by_cases h8 : i < 8
  · rw [decide_eq_true (show 136 - 8 ≤ 128 + i ∧ 128 + i < 136 by omega), decide_eq_true h8, decide_eq_true hi,
      Bool.true_and, Bool.true_and, Bool.and_true, show WotsCarry.wOff l + WotsCarry.wX l + (128 + i - (136 - 8)) =
      WotsCarry.wOff l + (WotsCarry.wX l + i) by omega]
  · rw [decide_eq_false (show ¬ (136 - 8 ≤ 128 + i ∧ 128 + i < 136) by omega), decide_eq_false h8]
    simp

theorem staticFree_hwMem : ∀ r ∈ hwMem, StaticFree r := by
  intro r hr; simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [StaticFree, SEL_LO]

/-- One `H_wots` trial against the carry target `x` (`PAT` holds the layer's pattern): the answer `ans` is accepted
    iff `decodeHWotsX l x ans` decodes (the `wcx` stub XORs `wotsPat l x` into `HOUT` before `decode_wots`). Cost:
    `22` steps / `21` cycles besides the hash and `decode_wots` (`≤ 460` steps, `≤ 537` cycles). -/
theorem hwTrial (sk : SecretKey) (msg : Message) (l tree leaf ctr : Nat) (cur : Node × Node) (x : BitVec 64)
    (hl : l < 4) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) (s : MachineState)
    (hpc : s.pc = 0x142c#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx9 : s.getReg .x9 = hwBase l leaf cur)
    (htail : HbufTail s tree cur) (hpat : PatAt s l x) :
    SimRun signImage s (hQuery (wireHWots l tree leaf ctr cur.1 cur.2)) 482
      (fun t ans c =>
        c.steps ≤ 482 ∧ c.cycles ≤ 558 + ORACLE_QUERY_RISCV_CYCLES ∧
        RegsPreserved hwClobT s t ∧ MemEqOutside hwMem s t ∧
        (∀ v, decodeHWotsX l x ans = some v → t.pc = 0x146c#64 ∧
          t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
          ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
        (decodeHWotsX l x ans = none → t.pc = 0x1460#64)) := by
  have hst1 := symRun_reloc tSymW tIndepW tcW s hpc trivial
  set s1 := tSymW.res.st.toState s (tSymW.res.pc.eval s + (0x142c#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1450#64 := by simp only [s1, SymState.toState_pc, tSymW.res, E.eval]; decide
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
  refine (SignHMsg.SimRun.then_steps_var (M := 472) hPreHash ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  set s2 := writeHash s1 ans
  have hpc2 : s2.pc = 0x1454#64 := by rw [writeHash_pc, hpc1]; decide
  have hw := writeHash_getMem_words s1 ans
  rw [hs1_x12] at hw
  -- `mv a0, gp`
  have hst3 := symRun_reloc tSymMv tIndepMv tcMv s2 hpc2 trivial
  set s3 := tSymMv.res.st.toState s2 (tSymMv.res.pc.eval s2 + (0x1454#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x1458#64 := by simp only [s3, SymState.toState_pc, tSymMv.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved tPresMv s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tMemNilMv s2 _
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 l := by
    simp [s3, tSymMv.res, RegFile.get, E.eval, s2, hregs1 .x3 (by decide), hx3]
  -- `call wcx`
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x145c#64).setPC 0x2ac0#64) :=
    Steps.of_jal_ra_code tcCdw 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x145c#64).setPC 0x2ac0#64
  have hs4m : ∀ a, s4.getMem a = s2.getMem a := fun a => by
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  have hs4_x12 : s4.getReg .x12 = ADDR_HOUT := by
    rw [hs4r .x12 (by decide), hregs3 .x12 (by decide)]
    simp only [s2, writeHash_getReg]; exact hs1_x12
  have hs4_x1 : s4.getReg .x1 = 0x145c#64 := by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  -- `PAT` survives the trial's `HBUF[0]` store and the hash
  have hs2_pat : ∀ a : Word, a = 4352#64 ∨ a = 4360#64 → s2.getMem a = s.getMem a := by
    intro a ha
    have hne : ∀ k : Nat, k < 32 → a ≠ ADDR_HOUT + BitVec.ofNat 64 k := by
      intro k hk heq; rcases ha with rfl | rfl <;>
        (have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
    rw [writeHash_getMem_ne s1 ans a (by rw [hs1_x12]; simpa using hne 0 (by omega))
      (by rw [hs1_x12]; exact hne 8 (by omega)) (by rw [hs1_x12]; exact hne 16 (by omega))
      (by rw [hs1_x12]; exact hne 24 (by omega)), hmt a (by rcases ha with rfl | rfl <;> decide)]
  -- `wcx`: `HOUT[0] ^= PAT[0]`, `HOUT[2] ^= PAT[2]`, `j decode_wots`
  have hobl5 : tSymXst.res.obligs s4 := by
    simp only [Result.obligs, tSymXst.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs4_x12]
    decide
  have hst5 := symRun_reloc tSymXst tIndepXst tcXst s4 rfl hobl5
  set s5 := tSymXst.res.st.toState s4 (tSymXst.res.pc.eval s4 + (0x2ac0#64 - 0x1000#64))
  have hpc5 : s5.pc = AutoLayout.SG_PC_decode_wots := by
    simp only [s5, SymState.toState_pc, tSymXst.res, E.eval]; decide
  have hregs5 : RegsPreserved [.x28, .x29, .x30, .x31] s4 s5 := SymState.regsPreserved tPresXst s4 _
  set pat := WotsCarry.wotsPat l x
  have hP0 : s4.getMem (ADDR_HOUT + 18446744073709551360#64) = pat.extractLsb' 0 64 := by
    rw [hs4m, show ADDR_HOUT + 18446744073709551360#64 = 4352#64 by decide, hs2_pat _ (Or.inl rfl)]; exact hpat.1
  have hP2 : s4.getMem (ADDR_HOUT + 18446744073709551368#64) = pat.extractLsb' 128 64 := by
    rw [hs4m, show ADDR_HOUT + 18446744073709551368#64 = 4360#64 by decide, hs2_pat _ (Or.inr rfl)]; exact hpat.2
  have hm5 : ∀ a, a ≠ ADDR_HOUT → a ≠ ADDR_HOUT + 16#64 → s5.getMem a = s4.getMem a := by
    intro a h0 h16
    simp [s5, tSymXst.res, memEval, Addr.eval, E.eval, hs4_x12, h0, h16]
  have hm5_0 : s5.getMem ADDR_HOUT = (ans ^^^ pat).extractLsb' 0 64 := by
    rw [extractLsb'_xor64, ← hP0, ← hw.1, ← hs4m]
    simp [s5, tSymXst.res, memEval, Addr.eval, E.eval, BinOp.eval, hs4_x12]
  have hm5_8 : s5.getMem (ADDR_HOUT + 8#64) = (ans ^^^ pat).extractLsb' 64 64 := by
    rw [hm5 _ (by decide) (by decide), hs4m, hw.2.1, extractLsb'_xor64, wotsPat_w1, BitVec.xor_zero]
  have hm5_16 : s5.getMem (ADDR_HOUT + 16#64) = (ans ^^^ pat).extractLsb' 128 64 := by
    rw [extractLsb'_xor64, ← hP2, ← hw.2.2.1, ← hs4m]
    simp [s5, tSymXst.res, memEval, Addr.eval, E.eval, BinOp.eval, hs4_x12]
  have hm25 : MemEqOutside [(0x1000, 0x1008), (0x1200, 0x1220)] s s5 := by
    intro a ha
    have h0 := ha (0x1000, 0x1008) (by simp)
    have h1 := ha (0x1200, 0x1220) (by simp)
    rw [hm5 a (by intro h; rw [h] at h1; simp [ADDR_HOUT] at h1) (by intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
      hs4m, writeHash_getMem_ne s1 ans a
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
      hmem1 a (fun r hr => by simp at hr; subst hr; exact h0)]
  have hs5_x2 : s5.getReg .x2 = s.getReg .x2 := by
    rw [hregs5 .x2 (by decide), hs4r .x2 (by decide), hregs3 .x2 (by decide)]
    simp only [s2, writeHash_getReg]; exact hregs1 .x2 (by decide)
  have hstat5 : SignStatic sk msg s5 :=
    hstat.of_memEqOutside hs5_x2 hm25
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  have hs5_x10 : s5.getReg .x10 = BitVec.ofNat 64 l := by
    rw [hregs5 .x10 (by decide), hs4r .x10 (by decide)]; exact hs3_x10
  obtain ⟨t6, n6, c6, hst6, hn6, hc6, hdw⟩ :=
    decodeWots_spec codeAt_decodeWots_sign l hl (ans ^^^ pat) s5 hpc5 hs5_x10 hstat5.ht hm5_0 hm5_8 hm5_16
  obtain ⟨hpc6, hfound6, hnone6, hregs6, hmem6⟩ := hdw
  have hpc6' : t6.pc = 0x145c#64 := by
    rw [hpc6, hregs5 .x1 (by decide), hs4_x1]; decide
  -- `bnez a0, sign_hwots_ok`
  have hst7 := symRun_reloc tSymBr tIndepBr tcBr t6 hpc6' trivial
  set t7 := tSymBr.res.st.toState t6 (tSymBr.res.pc.eval t6 + (0x145c#64 - 0x1000#64))
  have hregs7 : RegsPreserved [] t6 t7 := SymState.regsPreserved tPresBr t6 _
  have hmem7 : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil tMemNilBr t6 _
  have e5s : tSymXst.res.steps = 9 := rfl
  have e5c : tSymXst.res.cycles = 9 := rfl
  refine ⟨1 + 1 + 9 + n6 + 1, 1 + 1 + 9 + c6 + 1, t7, by omega,
    Steps.of_eq (hst3.trans (hj4.trans (hst5.trans (hst6.trans hst7))))
      (by rw [show tSymMv.res.steps = 1 from rfl, show tSymBr.res.steps = 1 from rfl, e5s]; omega)
      (by rw [show tSymMv.res.cycles = 1 from rfl, show tSymBr.res.cycles = 1 from rfl, e5c]; omega), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wireHWots]; omega
  · have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s3 :=
      (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans hregs3
        (fun _ h => h) (by decide)
    have r2 : RegsPreserved [.x1] s3 s4 :=
      (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have r12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s4 := r1.trans r2 (by decide) (by decide)
    have r5 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s s5 :=
      r12.trans hregs5 (by decide) (by decide)
    have r6 : RegsPreserved hwClobT s t6 := r5.trans hregs6 (by decide) (by decide)
    exact r6.trans hregs7 (fun _ h => h) (by simp)
  · intro a ha
    rw [hmem7, hmem6 a (fun r hr => by simp [decodeWotsMem] at hr; subst hr; exact ha _ (by simp [hwMem])),
      hm25 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [hwMem]))]
  · intro v hv
    obtain ⟨h10, h11, hdig⟩ := hfound6 v hv
    refine ⟨?_, by rw [hregs7 .x11 (by simp)]; exact h11, fun i hi => ?_⟩
    · simp only [t7, SymState.toState_pc, tSymBr.res, E.eval, CmpOp.eval, h10]; decide
    · rw [getByte_of_getMem (hmem7 _)]; exact hdig i hi
  · intro hv
    have h10 := hnone6 hv
    simp only [t7, SymState.toState_pc, tSymBr.res, E.eval, CmpOp.eval, h10]; decide

/-! ### 5. The counter search `sign_hwots_loop` against `searchLoop` -/

theorem hwSearch (sk : SecretKey) (msg : Message) (l tree leaf : Nat) (cur : Node × Node) (x : BitVec 64)
    (hl : l < 4) (hlf : leaf < 4096) :
    ∀ (fuel ctr : Nat) (s : MachineState), 1 ≤ fuel → ctr + fuel = htMaxCtr l →
      s.pc = 0x142c#64 → SignStatic sk msg s → s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr → s.getReg .x9 = hwBase l leaf cur →
      s.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) → HbufTail s tree cur → PatAt s l x →
      SimRun signImage s (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWotsX l x) fuel ctr)
        (485 * fuel)
        (fun t res c =>
          c.steps ≤ 485 * fuel ∧ c.cycles ≤ (561 + ORACLE_QUERY_RISCV_CYCLES) * fuel ∧
          RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
          match res with
          | none => t.pc = 0x2710#64
          | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x146c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
              ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) := by
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hstat hx3 hx8 hx9 hx21 htail hpat
    have hctr : ctr < htMaxCtr l := by omega
    have hT := hwTrial sk msg l tree leaf ctr cur x hl hlf (by omega) s hpc hstat hx3 hx8 hx9 htail hpat
    rw [searchLoop_succ']
    refine (SimRun.bind hT (m₂ := 3 + 485 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 3 + 485 * fuel' ∧ c.cycles ≤ 3 + (561 + ORACLE_QUERY_RISCV_CYCLES) * fuel' ∧
        RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
        match res with
        | none => t.pc = 0x2710#64
        | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x146c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
            ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i)
      (fun t ans c₁ hP _ => ?_)).conseq (by omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hfound, hnone⟩ := hP
      have htx8 : t.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregsT .x8 (by decide), hx8]
      have hregsT' : RegsPreserved hwClob s t := hregsT.mono (by decide)
      cases hdw : decodeHWotsX l x ans with
      | some v =>
        obtain ⟨hpcT, hx11T, hdigT⟩ := hfound v hdw
        refine (SimRun.of_steps_val (some (ctr, v)) (Steps.refl t)).conseq (by omega) ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregsT', hmemT, hctr, hpcT, htx8, hx11T, decodeHWots_valid hdw, hdigT⟩
      | none =>
        have hpcT := hnone hdw
        have hst1 := symRun_reloc tSymNx tIndepNx tcNx t hpcT trivial
        set t1 := tSymNx.res.st.toState t (tSymNx.res.pc.eval t + (0x1460#64 - 0x1000#64))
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
          have hpc1 : t1.pc = 0x1468#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            decide
          have hstJ := symRun_reloc tSymJ tIndepJ tcJ t1 hpc1 trivial
          set t2 := tSymJ.res.st.toState t1 (tSymJ.res.pc.eval t1 + (0x1468#64 - 0x1000#64))
          have hpc2 : t2.pc = 0x2710#64 := by simp only [t2, SymState.toState_pc, tSymJ.res, E.eval]; decide
          refine (SimRun.of_steps_val none (hst1.trans hstJ)).conseq (by simp [tSymNx.res, tSymJ.res]) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by simp [tSymNx.res, tSymJ.res], by simp [tSymNx.res, tSymJ.res],
            hregs_s1.trans (SymState.regsPreserved tPresJ t1 _) (fun _ h => h) (by simp),
            fun a ha => (SymState.memEq_of_nil tMemNilJ t1 _ a).trans (hmem_s1 a ha), hpc2⟩
        | succ f'' =>
          have hlt : ctr + 1 < htMaxCtr l := by omega
          have hpc1 : t1.pc = 0x142c#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hlt, decide_true, ↓reduceIte]
            decide
          have hstat1 : SignStatic sk msg t1 :=
            hstat.of_memEqOutside (hregs_s1 .x2 (by decide)) hmem_s1 staticFree_hwMem
          have hrec := ih (ctr + 1) t1 (by omega) (by omega) hpc1 hstat1
            (by rw [hregs_s1 .x3 (by decide), hx3]) ht1x8 (by rw [hregs_s1 .x9 (by decide), hx9])
            (by rw [hregs_s1 .x21 (by decide), hx21]) (htail.of_memEq hmem_s1) (hpat.of_memEq hmem_s1)
          refine (SimRun.steps_then hst1 hrec).conseq (by rw [show tSymNx.res.steps = 2 from rfl]; omega) ?_
          rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
          refine ⟨by simp [ExecCost.add, tSymNx.res]; omega, by simp [ExecCost.add, tSymNx.res]; omega,
            hregs_s1.trans hregs' (fun _ h => h) (fun _ h => h), hmem_s1.trans hmem', hm'⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hs1, hc1, _⟩, _, ⟨hs2, hc2, hregs, hmem, hm⟩, _, rfl⟩ _
      refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega,
        hregs, hmem, hm⟩

/-! ### 6. Straight-line pieces: `sign_ht_loop` prefix, `sign_hwots_ok`, loop tail -/

/-- The `sign_ht_loop` prefix (words `228..266`): the layer parameters, `HBUF w1..w7`, the `w0` base `s1`, then
    `j pstub` (word `266`). -/
theorem htPre0 (sk : SecretKey) (msg : Message) (l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hrp : remPos < 2 ^ 37) (s : MachineState) (hpc : s.pc = 0x1390#64) (hstat : SignStatic sk msg s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    ∃ u, Steps signImage s 39 39 u ∧ u.pc = 0x2a4c#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27, .x28] s u ∧
      MemEqOutside [(0x1008, 0x1040)] s u ∧
      u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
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
  set u := tSymPre.res.st.toState s (tSymPre.res.pc.eval s + (0x1390#64 - 0x1000#64))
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
  refine ⟨u, hst, ?_, SymState.regsPreserved tPresPre s _, ?_, ?_, hu18, ?_, hu20, ?_, ?_, ?_, ?_⟩
  · simp only [u, SymState.toState_pc, tSymPre.res, E.eval]; decide
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1008, 0x1040) (by simp)
    simp only [tSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; rw [heq] at h0; simp at h0)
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

/-! #### The pattern stub `pstub` (words `1683..1711`) -/

theorem pst_t0 (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 l <<< ((3#64 : Word).toNat % 64) + BitVec.ofNat 64 l +
      (if (BitVec.ofNat 64 l + 18446744073709551613#64).ult 1#64 = true then 1 else 0) =
      BitVec.ofNat 64 (9 * l + if l = 3 then 1 else 0) := by
  interval_cases l <;> decide

theorem pst_sh (l : Nat) (hl : l < 4) :
    (36#64 - BitVec.ofNat 64 (9 * l + if l = 3 then 1 else 0)).toNat % 64 = 36 - htBitOffset l := by
  interval_cases l <;> decide

theorem pst_off (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 (9 * l + if l = 3 then 1 else 0) + BitVec.ofNat 64 l <<< ((1#64 : Word).toNat % 64) + 16#64 =
      BitVec.ofNat 64 (WotsCarry.wOff l) := by
  interval_cases l <;> decide

theorem pst_wx (l : Nat) (hl : l < 4) :
    ((if (BitVec.ofNat 64 l).ult 2#64 = true then 1 else 0) ^^^ 1#64) + 3#64 = BitVec.ofNat 64 (WotsCarry.wX l) := by
  interval_cases l <;> decide

theorem pst_offN (l : Nat) (hl : l < 4) : (BitVec.ofNat 64 (WotsCarry.wOff l)).toNat % 64 = WotsCarry.wOff l := by
  interval_cases l <;> decide

theorem pst_wxN (l : Nat) (hl : l < 4) : (BitVec.ofNat 64 (WotsCarry.wX l)).toNat % 64 = WotsCarry.wX l := by
  interval_cases l <;> decide

theorem pst_wxS (l : Nat) (hl : l < 4) :
    (64#64 - BitVec.ofNat 64 (WotsCarry.wX l)).toNat % 64 = 64 - WotsCarry.wX l := by
  interval_cases l <;> decide

theorem pstA (l : Nat) (hl : l < 4) (s : MachineState) (hpc : s.pc = 0x2a4c#64)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ u, Steps signImage s 5 5 u ∧ u.pc = 0x2a60#64 ∧ RegsPreserved [.x5, .x6] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 (9 * l + if l = 3 then 1 else 0) := by
  have hst := symRun_reloc tSymPa tIndepPa tcPa s hpc trivial
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved tPresPa s _, SymState.memEq_of_nil tMemNilPa s _, ?_⟩
  · simp only [SymState.toState_pc, tSymPa.res, E.eval]; decide
  · simp only [SymState.toState_getReg, tSymPa.res, RegFile.get, E.eval, BinOp.eval, hx3]
    exact pst_t0 l hl

theorem pstB (tbl : Nat → Nat → BitVec 256) (pos l remPos : Nat) (hl : l < 4) (hpos : pos < POS_LIMIT)
    (hrp : remPos = pos / 2 ^ htBitOffset l) (s : MachineState) (hpc : s.pc = 0x2a60#64)
    (htbl : GcTable.TblAt s tbl) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (9 * l + if l = 3 then 1 else 0)) :
    ∃ u, Steps signImage s 7 7 u ∧ u.pc = 0x2a7c#64 ∧ RegsPreserved [.x7, .x28, .x29] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧ u.getReg .x29 = wcTgt tbl pos := by
  have hP : pos < 2 ^ 37 := by unfold POS_LIMIT HT_INST at hpos; omega
  have hside : pos / 2 ^ 36 < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hoff : htBitOffset l ≤ 28 := by interval_cases l <;> decide
  have hsh : BitVec.ofNat 64 remPos >>> (36 - htBitOffset l) = BitVec.ofNat 64 (pos / 2 ^ 36) := by
    have hr64 : remPos < 2 ^ 64 := by rw [hrp]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [bv_ofNat_shr hr64, hrp, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have haddr : 131072#64 - BitVec.ofNat 64 (pos / 2 ^ 36) <<< ((5#64 : Word).toNat % 64) + 96#64 =
      GcTable.tblW 8 ((pos / 2 ^ 36) ^^^ 1) 0 := by
    rcases (show pos / 2 ^ 36 = 0 ∨ pos / 2 ^ 36 = 1 by omega) with h | h <;> rw [h] <;> decide
  have hvalid : accessValid (GcTable.tblW 8 ((pos / 2 ^ 36) ^^^ 1) 0) 8 = true := by
    rcases (show pos / 2 ^ 36 = 0 ∨ pos / 2 ^ 36 = 1 by omega) with h | h <;> rw [h] <;> decide
  have hX : s.getMem (GcTable.tblW 8 ((pos / 2 ^ 36) ^^^ 1) 0) = wcTgt tbl pos := by
    have hj : (pos / 2 ^ 36) ^^^ 1 < 2 ^ (9 - 8) := by
      rcases (show pos / 2 ^ 36 = 0 ∨ pos / 2 ^ 36 = 1 by omega) with h | h <;> rw [h] <;> decide
    rw [(htbl 8 _ (by decide) hj).1]
    unfold wcTgt
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    rfl
  have hobl : tSymPb.res.obligs s := by
    simp only [Result.obligs, tSymPb.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx5, hx4,
      pst_sh l hl, hsh, haddr]
    exact hvalid
  have hst := symRun_reloc tSymPb tIndepPb tcPb s hpc hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved tPresPb s _, SymState.memEq_of_nil tMemNilPb s _, ?_⟩
  · simp only [SymState.toState_pc, tSymPb.res, E.eval]; decide
  · simp only [SymState.toState_getReg, tSymPb.res, RegFile.get, E.eval, BinOp.eval, hx5, hx4, pst_sh l hl, hsh, haddr]
    exact hX

theorem pstC (l : Nat) (hl : l < 4) (s : MachineState) (hpc : s.pc = 0x2a7c#64)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx5 : s.getReg .x5 = BitVec.ofNat 64 (9 * l + if l = 3 then 1 else 0)) :
    ∃ u, Steps signImage s 6 6 u ∧ u.pc = 0x2a94#64 ∧ RegsPreserved [.x5, .x7, .x30] s u ∧
      (∀ a, u.getMem a = s.getMem a) ∧ u.getReg .x5 = BitVec.ofNat 64 (WotsCarry.wOff l) ∧
      u.getReg .x30 = BitVec.ofNat 64 (WotsCarry.wX l) := by
  have hst := symRun_reloc tSymPc tIndepPc tcPc s hpc trivial
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved tPresPc s _, SymState.memEq_of_nil tMemNilPc s _, ?_,
    ?_⟩
  · simp only [SymState.toState_pc, tSymPc.res, E.eval]; decide
  · simp only [SymState.toState_getReg, tSymPc.res, RegFile.get, E.eval, BinOp.eval, hx5, hx3]
    exact pst_off l hl
  · simp only [SymState.toState_getReg, tSymPc.res, RegFile.get, E.eval, BinOp.eval, hx3]
    exact pst_wx l hl

theorem pstD (l : Nat) (hl : l < 4) (X : Word) (sC : MachineState) (hpc : sC.pc = 0x2a94#64)
    (h5 : sC.getReg .x5 = BitVec.ofNat 64 (WotsCarry.wOff l))
    (h30 : sC.getReg .x30 = BitVec.ofNat 64 (WotsCarry.wX l)) (h29 : sC.getReg .x29 = X) :
    ∃ u, Steps signImage sC 11 11 u ∧ u.pc = 0x142c#64 ∧ RegsPreserved [.x7, .x8, .x28, .x29, .x31] sC u ∧
      MemEqOutside [(0x1100, 0x1110)] sC u ∧ u.getReg .x8 = 0#64 ∧ PatAt u l X := by
  have hst := symRun_reloc tSymPd tIndepPd tcPd sC hpc trivial
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved tPresPd sC _, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, tSymPd.res, E.eval]; decide
  · intro a ha
    have h0 := ha (0x1100, 0x1110) (by simp)
    have hne1 : a ≠ 4352#64 := by intro h; rw [h] at h0; simp at h0
    have hne2 : a ≠ 4360#64 := by intro h; rw [h] at h0; simp at h0
    simp only [SymState.toState_getMem, tSymPd.res, memEval, Addr.eval, E.eval, BinOp.eval, hne1, hne2]
    simp
  · simp [tSymPd.res, RegFile.get, E.eval]
  · rw [wotsPat_w0]
    simp only [SymState.toState_getMem, tSymPd.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h30, h29,
      pst_offN l hl, pst_wxS l hl]
    simp
  · rw [wotsPat_w2]
    simp only [SymState.toState_getMem, tSymPd.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, h30, h29,
      pst_offN l hl, pst_wxN l hl]
    simp

/-- **`pstub`** (words `1683..1711`, `0x2a4c`): `side = tp >> (36 - 9 gp - [gp = 3])` (bit `36` of `pos`), the carry
    target `x = TBL[8][side ^ 1].lo0 = wcTgt tbl pos`, `PAT[0] ← (x >> wOff) << (64 - wX)`,
    `PAT[2] ← (x >> wOff >> wX) & 255`, `s0 ← 0`, `j sign_hwots_loop`. Proven as four straight-line pieces
    (`pstA`: `t0 = 9 gp + [gp = 3]`; `pstB`: the `TBL` load; `pstC`: `t0 = wOff`, `t5 = wX`; `pstD`: the two stores). -/
theorem pstub (tbl : Nat → Nat → BitVec 256) (pos l remPos : Nat) (hl : l < 4) (hpos : pos < POS_LIMIT)
    (hrp : remPos = pos / 2 ^ htBitOffset l) (s : MachineState) (hpc : s.pc = 0x2a4c#64)
    (htbl : GcTable.TblAt s tbl) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos) :
    ∃ u, Steps signImage s 29 29 u ∧ u.pc = 0x142c#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x28, .x29, .x30, .x31] s u ∧
      MemEqOutside [(0x1100, 0x1110)] s u ∧ u.getReg .x8 = 0#64 ∧ PatAt u l (wcTgt tbl pos) := by
  obtain ⟨sA, hstA, hpcA, hrA, hmA, hA5⟩ := pstA l hl s hpc hx3
  have htblA : GcTable.TblAt sA tbl := fun k j hk hj => by
    obtain ⟨e0, e8, e16⟩ := htbl k j hk hj; exact ⟨(hmA _).trans e0, (hmA _).trans e8, (hmA _).trans e16⟩
  obtain ⟨sB, hstB, hpcB, hrB, hmB, hB29⟩ :=
    pstB tbl pos l remPos hl hpos hrp sA hpcA htblA ((hrA .x4 (by decide)).trans hx4) hA5
  obtain ⟨sC, hstC, hpcC, hrC, hmC, hC5, hC30⟩ :=
    pstC l hl sB hpcB ((hrB .x3 (by decide)).trans ((hrA .x3 (by decide)).trans hx3))
      ((hrB .x5 (by decide)).trans hA5)
  obtain ⟨u, hstD, hpcD, hrD, hmD, hD8, hpat⟩ :=
    pstD l hl (wcTgt tbl pos) sC hpcC hC5 hC30 ((hrC .x29 (by decide)).trans hB29)
  have r1 : RegsPreserved [.x5, .x6, .x7, .x8, .x28, .x29, .x30, .x31] s sB := hrA.trans hrB (by decide) (by decide)
  have r2 : RegsPreserved [.x5, .x6, .x7, .x8, .x28, .x29, .x30, .x31] s sC := r1.trans hrC (by decide) (by decide)
  refine ⟨u, Steps.of_eq (hstA.trans (hstB.trans (hstC.trans hstD))) rfl rfl, hpcD,
    r2.trans hrD (by decide) (by decide), fun a ha => (hmD a ha).trans ((hmC a).trans ((hmB a).trans (hmA a))), hD8,
    hpat⟩

/-- The `sign_ht_loop` prefix with `pstub`: `68` steps from `sign_ht_loop` to `sign_hwots_loop`, the layer's carry
    pattern for the target `wcTgt tbl pos` in `PAT`. -/
theorem htPre (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (pos l remPos : Nat)
    (cur : Node × Node) (hl : l < 4) (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l)
    (s : MachineState) (hpc : s.pc = 0x1390#64) (hstat : SignStatic sk msg s) (htbl : GcTable.TblAt s tbl)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    ∃ u, Steps signImage s 68 68 u ∧ u.pc = 0x142c#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27, .x28, .x29, .x30, .x31] s u ∧
      MemEqOutside [(0x1008, 0x1040), (0x1100, 0x1110)] s u ∧
      u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
      u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
      u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
      HbufTail u (remPos / 2 ^ htHeight l) cur ∧ PatAt u l (wcTgt tbl pos) := by
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  obtain ⟨u0, hst0, hpc0, hregs0, hmem0, h9, h18, h19, h20, h21, h26, h27, htail0⟩ :=
    htPre0 sk msg l remPos cur hl hrp37 s hpc hstat hx3 hx4 hch
  have htbl0 : GcTable.TblAt u0 tbl := tblAt_of_memEq htbl hmem0 (by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; decide)
  obtain ⟨u, hst1, hpc1, hregs1, hmem1, h8, hpat⟩ :=
    pstub tbl pos l remPos hl hpos hrp u0 hpc0 htbl0 ((hregs0 .x3 (by decide)).trans hx3)
      ((hregs0 .x4 (by decide)).trans hx4)
  have k : ∀ r, r ∉ [Reg.x5, .x6, .x7, .x8, .x28, .x29, .x30, .x31] → u.getReg r = u0.getReg r := fun r h => hregs1 r h
  have hkeep : ∀ a : Word, 0x1008 ≤ a.toNat → a.toNat < 0x1040 → u.getMem a = u0.getMem a := by
    intro a h1 h2; apply hmem1 a; intro r hr; simp at hr; subst hr; dsimp only; omega
  refine ⟨u, Steps.of_eq (hst0.trans hst1) rfl rfl, hpc1, hregs0.trans hregs1 (by decide) (by decide), ?_, h8,
    (k .x9 (by decide)).trans h9, (k .x18 (by decide)).trans h18, (k .x19 (by decide)).trans h19,
    (k .x20 (by decide)).trans h20, (k .x21 (by decide)).trans h21, (k .x26 (by decide)).trans h26,
    (k .x27 (by decide)).trans h27, ?_, hpat⟩
  · intro a ha
    rw [hmem1 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
      hmem0 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp))]
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := htail0
    exact ⟨(hkeep _ (by decide) (by decide)).trans e1, (hkeep _ (by decide) (by decide)).trans e2,
      (hkeep _ (by decide) (by decide)).trans e3, (hkeep _ (by decide) (by decide)).trans e4,
      (hkeep _ (by decide) (by decide)).trans e5, (hkeep _ (by decide) (by decide)).trans e6,
      (hkeep _ (by decide) (by decide)).trans e7⟩

/-- The `CTRS` cells written by `sign_hwots_ok` (`CTRS[1 + l]` and `CTRS[6]`). -/
def okMem (l : Nat) : List (Nat × Nat) := [(0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388)]

theorem ctrs48_ne (l : Nat) (hl : l < 4) : (4992#64 : Word) ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

/-- `remu` by the wire radix `1208151` (`htWireRadix`) on a counter value. -/
theorem rv64_remu_radix (ctr : Nat) (hc : ctr < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 ctr) 1208151#64 = BitVec.ofNat 64 (ctr % 1208151) := by
  apply BitVec.eq_of_toNat_eq
  unfold rv64_remu
  have hne : (1208151#64 == 0#64) = false := by decide
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) hc)]

/-- `sign_hwots_ok` (words `283..299`): the step-1 index goes to `CTRS[6]`, the found counter is
    stored in `CTRS[1 + l]` modulo the wire radix `htWireRadix l = 1208151`, then `s5 = OB`, `s0 = AB`,
    `s1 = gp` and `call gtree` (`0x2850`). -/
theorem hwOk (sk : SecretKey) (msg : Message) (l ctr sI : Nat) (hl : l < 4) (hctr : ctr < 2 ^ 64)
    (s : MachineState)
    (hpc : s.pc = 0x146c#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 sI) :
    ∃ u, Steps signImage s 17 20 u ∧ u.pc = 0x2850#64 ∧
      u.getReg .x1 = 0x14b0#64 ∧ u.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) ∧
      u.getReg .x9 = BitVec.ofNat 64 l ∧ u.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) ∧
      RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s u ∧ MemEqOutside (okMem l) s u ∧
      u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      u.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) := by
  have hobl : tSymOk1.res.obligs s := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, sh3]
       decide)
  have hst1 := symRun_reloc tSymOk1 tIndepOk1 tcOk1 s hpc hobl
  set s1 := tSymOk1.res.st.toState s (tSymOk1.res.pc.eval s + (0x146c#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1490#64 := by simp only [s1, SymState.toState_pc, tSymOk1.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x8] s s1 := SymState.regsPreserved tPresOk1 s _
  have haddr : ((s.getReg .x3 + 1#64) <<< 3 + 4944#64) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    rw [hx3]; exact ctrs_addr l hl
  have hmA : s1.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      ↓reduceIte, hx8]
    exact rv64_remu_radix ctr hctr
  have hmB : s1.getMem 4992#64 = BitVec.ofNat 64 sI := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      ctrs48_ne l hl, ↓reduceIte, hx11]
  have hmemS : MemEqOutside (okMem l) s s1 := by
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
  have hstat1 : SignStatic sk msg s1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmemS hsf
  have hx3' : s1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  obtain ⟨_, _, _, _, mOB, mAB⟩ := htp_mem s1 l hl hstat1.ht
  have hobl2 : tSymOk2.res.obligs s1 := by
    simp only [Result.obligs, tSymOk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3', sh7]
    exact ⟨htp_valid l 104 hl (by omega) (by omega), htp_valid l 72 hl (by omega) (by omega)⟩
  have hst2 := symRun_reloc tSymOk2 tIndepOk2 tcOk2 s1 hpc1 hobl2
  set s2 := tSymOk2.res.st.toState s1 (tSymOk2.res.pc.eval s1 + (0x1490#64 - 0x1000#64))
  have hpc2 : s2.pc = 0x14ac#64 := by simp only [s2, SymState.toState_pc, tSymOk2.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s1 s2 := SymState.regsPreserved tPresOk2 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilOk2 s1 _
  have hj := Steps.of_jal_ra_code (s := s2) tcCbt 0 _ _ rfl rfl 0x14b0#64 0x2850#64 rfl
    (by decide) (by rw [hpc2]; rfl)
  set u := (s2.setReg .x1 0x14b0#64).setPC 0x2850#64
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
  · intro a ha; rw [hum, hmem2, hmemS a ha]
  · rw [hum, hmem2, show ADDR_CTRS + 48#64 = 4992#64 by decide, hmB]
  · rw [hum, hmem2, hmA]

/-- Loop tail (`rel 300..303`): `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`. -/
theorem htTail (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = 0x14b0#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if l + 1 < 4 then 0x1390#64 else 0x14c0#64) ∧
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
    1 ≤ htHeight l ∧ htHeight l ≤ 10 ∧ 2 ≤ htL l ∧ htL l ≤ 24 ∧ 45 ≤ htOthBase l ∧ 4 ≤ htAuthBase l ∧
    9 + l < 14 + htOthBase l ∧ 14 + htOthBase l + htL l - 1 ≤ 139 + htAuthBase l ∧
    139 + htAuthBase l + htHeight l ≤ N_NARR ∧
    htOthBase l + (htL l - 1) = htOthBase (l + 1) ∧ htAuthBase l + htHeight l = htAuthBase (l + 1) ∧
    htBitOffset l + htHeight l = htBitOffset (l + 1) ∧ htOthBase (l + 1) ≤ 125 ∧ htAuthBase (l + 1) ≤ 41 ∧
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
   (SEL_LO - 48, SEL_LO), narrRng (9 + l) (9 + l), narrRng (14 + htOthBase l) (14 + htOthBase l + htL l - 2),
   narrRng (139 + htAuthBase l) (139 + htAuthBase l + htHeight l - 1)]

/-- Footprint of one whole layer. -/
def layerMem (l : Nat) : List (Nat × Nat) := hwMem ++ (0x1008, 0x1040) :: (0x1100, 0x1110) :: okMem l ++ treeMem l

theorem treeMem_gap (l a : Nat) (h1 : 0x1220 ≤ a) (h2 : a < 0x1600) :
    ∀ r ∈ treeMem l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  simp only [treeMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SEL_LO]; omega)

theorem hbtFrame_memEq {l leaf sI : Nat} (hl : l < 4) (hsI : sI < htL l) {u t : MachineState}
    (hsp : u.getReg .x2 = SEL_BASE)
    (h : BuildTree.HbtMemFrame (u.getReg .x2) (BuildTree.hbtWritten (some leaf) l (14 + htOthBase l)
      (139 + htAuthBase l) sI (htL l) (htHeight l)) u t) :
    MemEqOutside (treeMem l) u t := by
  obtain ⟨hhi, hnarr⟩ := h
  obtain ⟨hh1, _, hL2, _⟩ := ht_cfg l hl
  intro a ha
  have h1 := ha (narrRng (9 + l) (9 + l)) (by simp [treeMem])
  have h2 := ha (narrRng (14 + htOthBase l) (14 + htOthBase l + htL l - 2)) (by simp [treeMem])
  have h3 := ha (narrRng (139 + htAuthBase l) (139 + htAuthBase l + htHeight l - 1)) (by simp [treeMem])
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

/-! ### 8. The layer tree call (`gtree`) -/

/-- The `gcp` auth-copy loop (`signCode[1560..1581)`, `21` steps per node): for `i = k .. 8`,
    `NARR[ab + i] ← TBL` node `(i, (leaf >> i) ^^^ 1)`; exits to `jal gl3` (word `1581`). -/
theorem gcpLoop (tbl : Nat → Nat → BitVec 256) (leaf ab : Nat) (hleaf : leaf < 512) (hab : ab + 9 ≤ N_NARR) :
    ∀ n k (s : MachineState), k + n = 9 → 1 ≤ n → s.pc = 0x2860#64 →
      s.getReg .x7 = BitVec.ofNat 64 k → s.getReg .x28 = BitVec.ofNat 64 (leaf / 2 ^ k) →
      s.getReg .x8 = BitVec.ofNat 64 ab → GcTable.TblAt s tbl →
      ∃ t, Steps signImage s (21 * n) (21 * n) t ∧ t.pc = 0x28b4#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28] s t ∧
        (∀ a : Word, (∀ i, k ≤ i → i < 9 →
            a.toNat < 0x3000 + 32 * (ab + i) ∨ 0x3000 + 32 * (ab + i) + 24 ≤ a.toNat) →
          t.getMem a = s.getMem a) ∧
        (∀ i, k ≤ i → i < 9 → NarrAt t (ab + i) (merkleNodeOf (tbl i ((leaf / 2 ^ i) ^^^ 1)))) := by
  intro n
  induction n with
  | zero => intro k s _ h1; omega
  | succ n ih =>
    intro k s hkn _ hpc hx7 hx28 hx8 htbl
    have hk : k < 9 := by omega
    have hab' : ab + k < N_NARR := by omega
    have hP := two_pow_9sub_le k
    have hj : (leaf / 2 ^ k) ^^^ 1 < 2 ^ (9 - k) := topSib_lt leaf k hleaf hk
    have hld0 := gcp_ld k (leaf / 2 ^ k) 131072 0 hk rfl
    have hld8 := gcp_ld k (leaf / 2 ^ k) 131080 8 hk rfl
    have hld16 := gcp_ld k (leaf / 2 ^ k) 131088 16 hk rfl
    have hst0 := gcp_st ab k 12288 0 rfl
    have hst8 := gcp_st ab k 12296 8 rfl
    have hst16 := gcp_st ab k 12304 16 rfl
    have hn0 := @narrW_toNat (ab + k) 0 hab' (by decide)
    have hn8 := @narrW_toNat (ab + k) 8 hab' (by decide)
    have hn16 := @narrW_toNat (ab + k) 16 hab' (by decide)
    have ht0 := tblW_toNat k _ 0 hj (by decide)
    have ht8 := tblW_toNat k _ 8 hj (by decide)
    have ht16 := tblW_toNat k _ 16 hj (by decide)
    unfold N_NARR at hab'
    have hobl : tSymGcp.res.obligs s := by
      simp only [Result.obligs, tSymGcp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx7, hx28, hx8,
        hld0, hld8, hld16, hst0, hst8, hst16]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;>
        first
        | (rw [hn16]; (try unfold MEMORY_BYTES); omega) | (rw [hn8]; (try unfold MEMORY_BYTES); omega)
        | (rw [hn0]; (try unfold MEMORY_BYTES); omega) | (rw [ht16]; (try unfold MEMORY_BYTES); omega)
        | (rw [ht8]; (try unfold MEMORY_BYTES); omega) | (rw [ht0]; (try unfold MEMORY_BYTES); omega)
    have hstep := symRun_reloc tSymGcp tIndepGcp tcGcp s hpc hobl
    set s1 := tSymGcp.res.st.toState s (tSymGcp.res.pc.eval s + (0x2860#64 - 0x1000#64)) with hs1
    have hregs1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28] s s1 := SymState.regsPreserved tPresGcp s _
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (k + 1) := by
      simp only [s1, SymState.toState_getReg, tSymGcp.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (leaf / 2 ^ (k + 1)) := by
      simp only [s1, SymState.toState_getReg, tSymGcp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [show ((1#64 : Word).toNat % 64) = 1 from rfl, bv_ofNat_shr (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)),
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 ab := (hregs1 .x8 (by decide)).trans hx8
    have hne0_16 : narrW (ab + k) 0 ≠ narrW (ab + k) 16 := fun h => by
      have := congrArg BitVec.toNat h; rw [hn0, hn16] at this; omega
    have hne0_8 : narrW (ab + k) 0 ≠ narrW (ab + k) 8 := fun h => by
      have := congrArg BitVec.toNat h; rw [hn0, hn8] at this; omega
    have hne8_16 : narrW (ab + k) 8 ≠ narrW (ab + k) 16 := fun h => by
      have := congrArg BitVec.toNat h; rw [hn8, hn16] at this; omega
    -- one iteration writes only `NARR[ab + k]`
    have hmem1 : ∀ a : Word, (a.toNat < 0x3000 + 32 * (ab + k) ∨ 0x3000 + 32 * (ab + k) + 24 ≤ a.toNat) →
        s1.getMem a = s.getMem a := by
      intro a ha
      refine SymState.memEqOutside (ranges := [(0x3000 + 32 * (ab + k), 0x3000 + 32 * (ab + k) + 24)]) s _ ?_ a
        (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact ha)
      intro kv hkv b hb
      have hb1 := hb _ (List.mem_singleton.mpr rfl)
      simp only [tSymGcp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl
      · simp only [Addr.eval, E.eval, BinOp.eval, hx7, hx8, hst16]; intro heq; rw [heq, hn16] at hb1; omega
      · simp only [Addr.eval, E.eval, BinOp.eval, hx7, hx8, hst8]; intro heq; rw [heq, hn8] at hb1; omega
      · simp only [Addr.eval, E.eval, BinOp.eval, hx7, hx8, hst0]; intro heq; rw [heq, hn0] at hb1; omega
    have hnarr1 : NarrAt s1 (ab + k) (merkleNodeOf (tbl k ((leaf / 2 ^ k) ^^^ 1))) := by
      obtain ⟨t0, t8, t16⟩ := htbl k _ hk hj
      refine ⟨?_, ?_, ?_⟩
      · simp only [s1, SymState.toState_getMem, tSymGcp.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx8, hx28,
          hst0, hst8, hst16, hld0, hld8, hld16, hne0_16, hne0_8, ↓reduceIte]
        exact t0
      · simp only [s1, SymState.toState_getMem, tSymGcp.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx8, hx28,
          hst0, hst8, hst16, hld0, hld8, hld16, hne8_16, ↓reduceIte]
        exact t8
      · simp only [s1, SymState.toState_getMem, tSymGcp.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx8, hx28,
          hst0, hst8, hst16, hld0, hld8, hld16, ↓reduceIte]
        exact t16
    have htbl1 : GcTable.TblAt s1 tbl :=
      tblAt_of_memEq (ranges := [(0x3000 + 32 * (ab + k), 0x3000 + 32 * (ab + k) + 24)]) htbl
        (fun a ha => hmem1 a (ha _ (List.mem_singleton.mpr rfl)))
        (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)
    have hslt : BitVec.slt (BitVec.ofNat 64 k + 1#64) 9#64 = decide (k + 1 < 9) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show (9#64 : Word) = BitVec.ofNat 64 9 from rfl]
      exact BgsOwnerBase.bv_ofNat_slt_small (by omega) (by omega)
    have hpc1 : s1.pc = if k + 1 < 9 then 0x2860#64 else 0x28b4#64 := by
      simp only [s1, SymState.toState_pc, tSymGcp.res, E.eval, CmpOp.eval, BinOp.eval, hx7, hslt]
      by_cases hlt : k + 1 < 9 <;> simp only [hlt, decide_eq_true_eq, ↓reduceIte] <;> decide
    cases n with
    | zero =>
      refine ⟨s1, Steps.of_eq hstep rfl rfl, by rw [hpc1, if_neg (by omega)], hregs1, ?_, ?_⟩
      · intro a ha; exact hmem1 a (ha k le_rfl hk)
      · intro i hi1 hi2
        have hik : i = k := by omega
        subst hik; exact hnarr1
    | succ n' =>
      have hlt : k + 1 < 9 := by omega
      obtain ⟨t, hstT, hpcT, hregsT, hmemT, hnarrT⟩ :=
        ih (k + 1) s1 (by omega) (by omega) (by rw [hpc1, if_pos hlt]) hs1_7 hs1_28 hs1_8 htbl1
      refine ⟨t, Steps.of_eq (hstep.trans hstT) (by rw [show tSymGcp.res.steps = 21 from rfl]; ring)
        (by rw [show tSymGcp.res.cycles = 21 from rfl]; ring), hpcT, hregs1.trans hregsT (fun _ h => h) (fun _ h => h),
        ?_, ?_⟩
      · intro a ha
        rw [hmemT a (fun i hi1 hi2 => ha i (by omega) hi2), hmem1 a (ha k le_rfl hk)]
      · intro i hi1 hi2
        by_cases hik : i = k
        · subst hik
          have hkeep : ∀ d, d < 24 → t.getMem (narrW (ab + i) d) = s1.getMem (narrW (ab + i) d) := fun d hd =>
            hmemT _ (fun i' hi1' hi2' => by rw [@narrW_toNat (ab + i) d (by unfold N_NARR; omega) (by omega)]; omega)
          exact ⟨(hkeep 0 (by omega)).trans hnarr1.1, (hkeep 8 (by omega)).trans hnarr1.2.1,
            (hkeep 16 (by omega)).trans hnarr1.2.2⟩
        · exact hnarrT i (by omega) hi2

/-- `hbt_climb` at the end of a height-`0` call (`rel 152..153`): `blt s4, zero` not taken (`s4 = tl ≥ 0`),
    `bge s8, s3` taken (`s8 = s3 = 0`) to `hbt_no_auth` (`rel 159`). -/
theorem hbtClimbExit0 {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : BuildTree.HtBuildTreeLayout image base rcBase wsnBase hrBase) (tl : Nat) (htl : tl < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 152))
    (hs3 : s.getReg .x19 = 0#64) (hs4 : s.getReg .x20 = BitVec.ofNat 64 tl) (hs8 : s.getReg .x24 = 0#64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 159) ∧ RegsPreserved [] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubC0 := lay.seg5_sub 6 1 (by decide)
  have hsubC1 := lay.seg5_sub 7 1 (by decide)
  have hstC0 := symRun_reloc BuildTree.hbtSymClimb0 BuildTree.hbtIndepClimb0 hsubC0 s hpc trivial
  set s1 := BuildTree.hbtSymClimb0.res.st.toState s
    (BuildTree.hbtSymClimb0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * (146 + 6)) - 0x1000#64))
  have hregsC0 : RegsPreserved [] s s1 := SymState.regsPreserved BuildTree.hbtPresClimb0 s _
  have hmemC0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil BuildTree.hbtMemNilClimb0 s _
  have hnslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
    rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, BgsOwnerBase.bv_ofNat_slt_small (by omega) (by decide)]; simp
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * (146 + 7)) := by
    simp only [s1, SymState.toState_pc, BuildTree.hbtSymClimb0.res, E.eval, CmpOp.eval, hs4, hnslt0,
      Bool.false_eq_true, ↓reduceIte]
    exact BuildTree.bv_reloc_idx base (146 + 6) 1
  have hstC1 := symRun_reloc BuildTree.hbtSymClimb1 BuildTree.hbtIndepClimb1 hsubC1 s1 hpc1 trivial
  set s2 := BuildTree.hbtSymClimb1.res.st.toState s1
    (BuildTree.hbtSymClimb1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * (146 + 7)) - 0x1000#64))
  have hregsC1 : RegsPreserved [] s1 s2 := SymState.regsPreserved BuildTree.hbtPresClimb1 s1 _
  have hmemC1 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil BuildTree.hbtMemNilClimb1 s1 _ a).trans (hmemC0 a)
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 159) := by
    simp only [s2, SymState.toState_pc, BuildTree.hbtSymClimb1.res, E.eval, CmpOp.eval,
      hregsC0 .x24 (by simp), hregsC0 .x19 (by simp), hs8, hs3,
      show BitVec.slt (0#64 : Word) 0#64 = false from rfl, Bool.not_false, ↓reduceIte]
    exact BuildTree.bv_reloc_idx base (146 + 7) 6
  exact ⟨s2, Steps.of_eq (hstC0.trans hstC1) rfl rfl, hpc2,
    (hregsC0.trans hregsC1 (fun _ h => h) (fun _ h => h)), hmemC1⟩

/-- The write footprint of the layer-`3` target leaf (`hbtLeafSkip_spec` at `sp = SEL_BASE`) lies in `treeMem 3`. -/
theorem leafSkipFrame_memEq {sI : Nat} (hsI : sI < htL 3) {s t : MachineState}
    (hhi : BuildTree.HighMemEqOutside (BuildTree.hbtLeafFineMem SEL_BASE) s t)
    (hn : BuildTree.NarrEqExcept (fun j => ∃ ci < htL 3, j = chainIdxNat 3 (14 + htOthBase 3) sI ci) s t) :
    MemEqOutside (treeMem 3) s t := by
  intro a ha
  have h1 := ha (narrRng (9 + 3) (9 + 3)) (by simp [treeMem])
  have h2 := ha (narrRng (14 + htOthBase 3) (14 + htOthBase 3 + htL 3 - 2)) (by simp [treeMem])
  simp only [narrRng, htOthBase, htL] at h1 h2 hsI
  by_cases hN : 0x3000 ≤ a.toNat ∧ a.toNat < 0x46c0
  · apply hn a hN.1 hN.2
    rintro j ⟨ci, hci, rfl⟩
    simp only [htL] at hci
    simp only [htOthBase]
    unfold chainIdxNat; split_ifs <;> omega
  · apply hhi a (by omega)
    intro rng hrng
    simp only [BuildTree.hbtLeafFineMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    have hsel : SEL_BASE.toNat = SEL_LO := rfl
    rcases hrng with rfl | rfl | rfl | rfl | rfl
    · have := ha (0x1000, 0x11c0) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (0x1200, 0x1220) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (0x2800, 0x2980) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (0x2a00, 0x2a80) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (SEL_LO - 48, SEL_LO) (by simp [treeMem]); dsimp only at this ⊢; rw [hsel]; omega

/-- Layer-`3` tree bound: `gtree` head `4` + `gcp` `189` + `jal` `1` + `gl3` `10` + `leafSkipM` (`≤ 55000` steps /
    `314000` cycles) + climb `2` + `hbt_tree_done` `1` + epilogue `7` + trailer `2`. -/
def L3_TREE_STEPS : Nat := 55216
def L3_TREE_CYCLES : Nat := 314216

def TREE_STEPS_G (l : Nat) : Nat := if l < 3 then 2 + BuildTree.htBuildTreeMaxSteps (htHeight l) else L3_TREE_STEPS
def TREE_CYCLES_G (l : Nat) : Nat :=
  if l < 3 then 2 + BuildTree.htBuildTreeMaxCycles (htHeight l) else L3_TREE_CYCLES

/-- What the layer tree call leaves behind (at word `300`). Against the pre-gate-carry `ht_build_tree` call, layer `3`
    returns through the trailer, so `ra` is clobbered as well. -/
def TreeCoreG (l sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node) : Prop :=
  t.pc = 0x14b0#64 ∧ (l < 3 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  (∀ ci < htL l, NarrAt t (chainIdxNat l (14 + htOthBase l) sI ci) (r.2.2.getD ci 0)) ∧
  (∀ h < htHeight l, NarrAt t (139 + htAuthBase l + h) (r.2.1.getD h 0)) ∧
  RegsPreserved (.x1 :: BuildTree.htBuildTreeClob) u t ∧ MemEqOutside (treeMem l) u t

/-- Postcondition of the layer tree call. -/
def TreePostG (l _leaf sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node)
    (c : ExecCost) : Prop :=
  TreeCoreG l sI u t r ∧ c.steps ≤ TREE_STEPS_G l ∧ c.cycles ≤ TREE_CYCLES_G l

/-- Layer-`3` `gtree` up to `jal gl3` (`194` steps): head (`bne` not taken), `t2 = 0`, `t3 = leaf`, and `gcp` (the
    auth path into `NARR[171..179]`), then `jal gl3`. -/
theorem gtree3_preA (tbl : Nat → Nat → BitVec 256) (leaf : Nat)
    (hleaf512 : leaf < 512) (u : MachineState) (hpc : u.pc = 0x2850#64) (htbl : GcTable.TblAt u tbl)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase 3)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 3)
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) :
    ∃ u4, Steps signImage u 194 194 u4 ∧ u4.pc = 0x28c0#64 ∧ u4.getReg .x1 = 0x28b8#64 ∧
      (∀ rg, rg ∉ ([.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x28] : List Reg) → u4.getReg rg = u.getReg rg) ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * 171 ∨ 0x3000 + 32 * 179 + 24 ≤ a.toNat) → u4.getMem a = u.getMem a) ∧
      (∀ h < 9, NarrAt u4 (171 + h) (merkleNodeOf (tbl h ((leaf / 2 ^ h) ^^^ 1)))) := by
  have hstA := symRun_reloc tSymGtA tIndepGtA tcGtA u hpc trivial
  set u1 := tSymGtA.res.st.toState u (tSymGtA.res.pc.eval u + (0x2850#64 - 0x1000#64)) with hu1
  have hpc1 : u1.pc = 0x2858#64 := by
    simp only [u1, SymState.toState_pc, tSymGtA.res, E.eval, CmpOp.eval, hx9]; decide
  have hregs1 : RegsPreserved [.x5] u u1 := SymState.regsPreserved tPresGtA u _
  have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilGtA u _
  have hstB := symRun_reloc tSymGtB tIndepGtB tcGtB u1 hpc1 trivial
  set u2 := tSymGtB.res.st.toState u1 (tSymGtB.res.pc.eval u1 + (0x2858#64 - 0x1000#64)) with hu2
  have hpc2 : u2.pc = 0x2860#64 := by simp only [u2, SymState.toState_pc, tSymGtB.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x7, .x28] u1 u2 := SymState.regsPreserved tPresGtB u1 _
  have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil tMemNilGtB u1 _
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 0 := by simp [u2, tSymGtB.res, RegFile.get, E.eval]
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 (leaf / 2 ^ 0) := by
    simp only [u2, SymState.toState_getReg, tSymGtB.res, RegFile.get, E.eval]
    rw [hregs1 .x20 (by decide), hx20, pow_zero, Nat.div_one]
  have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 171 := by
    rw [hregs2 .x8 (by decide), hregs1 .x8 (by decide), hx8]; rfl
  have htbl2 : GcTable.TblAt u2 tbl :=
    tblAt_of_memEq (ranges := []) htbl (fun a _ => (hmem2 a).trans (hmem1 a)) (by simp)
  obtain ⟨u3, hstC, hpc3, hregs3, hmem3, hnarr3⟩ :=
    gcpLoop tbl leaf 171 hleaf512 (by decide) 9 0 u2 rfl (by omega) hpc2 hu2_7 hu2_28 hu2_8 htbl2
  have hstD : Steps signImage u3 1 1 ((u3.setReg .x1 0x28b8#64).setPC 0x28c0#64) :=
    Steps.of_jal_ra_code tcGcall 0 _ _ rfl rfl _ _ rfl (by decide) u3 (by rw [hpc3]; rfl)
  set u4 := (u3.setReg .x1 0x28b8#64).setPC 0x28c0#64 with hu4
  have hu4m : ∀ a, u4.getMem a = u3.getMem a := fun a => by
    simp only [u4, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu4r : ∀ rg, rg ≠ .x1 → u4.getReg rg = u3.getReg rg := fun rg h => by
    simp only [u4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  refine ⟨u4, Steps.of_eq (((hstA.trans hstB).trans hstC).trans hstD) rfl rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [u4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · intro rg hrg
    rw [hu4r rg (by intro h; apply hrg; simp [h]), hregs3 rg (not_mem_of_sub hrg (by decide)),
      hregs2 rg (not_mem_of_sub hrg (by decide)), hregs1 rg (not_mem_of_sub hrg (by decide))]
  · intro a h1
    rw [hu4m, hmem3 a (fun i _ hi => by omega), hmem2, hmem1]
  · intro h hh
    exact narrAt_of_eq hu4m (hnarr3 h (Nat.zero_le _) hh)

/-- A frame read after `gl3`, through `readMem_sound` (no unfolding of the symbolic state). -/
theorem gl3_rd (u : MachineState) (pc : Word) (c : Word) (e : E)
    (h : readMem {} ⟨some (.reg .x2), c⟩ tSymGl3.res.st.mem = some (e, [])) :
    (tSymGl3.res.st.toState u pc).getMem (u.getReg .x2 + c) = e.eval u :=
  readMem_sound h u (fun o ho => by simp at ho)

/-- `gl3` (`10` steps): the `ht_build_tree` prologue with `s6 = s4`, `s3 = 0`, entering `hbt_leaf_loop`. -/
theorem gtree3_preB (s : MachineState) (hpc : s.pc = 0x28c0#64) (hx2 : s.getReg .x2 = SEL_BASE) :
    ∃ t, Steps signImage s 10 10 t ∧
      t.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x2 = SEL_BASE - 48#64 ∧ t.getReg .x17 = 1#64 ∧ t.getReg .x19 = 0#64 ∧
      t.getReg .x22 = s.getReg .x20 ∧ RegsPreserved [.x2, .x17, .x19, .x22] s t ∧
      t.getMem (SEL_BASE - 48#64) = s.getReg .x1 ∧ t.getMem (SEL_BASE - 48#64 + 8#64) = s.getReg .x22 ∧
      t.getMem (SEL_BASE - 48#64 + 16#64) = s.getReg .x23 ∧
      t.getMem (SEL_BASE - 48#64 + 24#64) = s.getReg .x24 ∧
      t.getMem (SEL_BASE - 48#64 + 32#64) = s.getReg .x25 ∧
      MemEqOutside [(SEL_LO - 48, SEL_LO)] s t := by
  have hobE : tSymGl3.res.obligs s := by
    simp only [Result.obligs, tSymGl3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact accessValid_of_nat _ 8 (by decide) (by decide)
  have hstE := symRun_reloc tSymGl3 tIndepGl3 tcGl3 s hpc hobE
  set t := tSymGl3.res.st.toState s (tSymGl3.res.pc.eval s + (0x28c0#64 - 0x1000#64)) with ht
  have e48 : SEL_BASE + 18446744073709551568#64 = SEL_BASE - 48#64 := by decide
  have e40 : SEL_BASE + 18446744073709551576#64 = SEL_BASE - 48#64 + 8#64 := by decide
  have e32 : SEL_BASE + 18446744073709551584#64 = SEL_BASE - 48#64 + 16#64 := by decide
  have e24 : SEL_BASE + 18446744073709551592#64 = SEL_BASE - 48#64 + 24#64 := by decide
  have e16 : SEL_BASE + 18446744073709551600#64 = SEL_BASE - 48#64 + 32#64 := by decide
  refine ⟨t, Steps.of_eq hstE rfl rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved tPresGl3 s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, SymState.toState_pc, tSymGl3.res, E.eval]; decide
  · simp only [t, SymState.toState_getReg, tSymGl3.res, RegFile.get, E.eval, BinOp.eval, hx2, e48]
  · simp [t, tSymGl3.res, RegFile.get, E.eval]
  · simp [t, tSymGl3.res, RegFile.get, E.eval]
  · simp [t, tSymGl3.res, RegFile.get, E.eval]
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x28c0#64 - 0x1000#64)) 18446744073709551568#64 (.reg .x1) rfl
    rw [hx2, e48] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x28c0#64 - 0x1000#64)) 18446744073709551576#64 (.reg .x22) rfl
    rw [hx2, e40] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x28c0#64 - 0x1000#64)) 18446744073709551584#64 (.reg .x23) rfl
    rw [hx2, e32] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x28c0#64 - 0x1000#64)) 18446744073709551592#64 (.reg .x24) rfl
    rw [hx2, e24] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x28c0#64 - 0x1000#64)) 18446744073709551600#64 (.reg .x25) rfl
    rw [hx2, e16] at h; exact h
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (SEL_LO - 48, SEL_LO) (by simp)
    simp only [tSymGl3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hx2]; intro heq; rw [heq] at h1; revert h1; decide)

/-- Layer-`3` exit after the target leaf (`12` steps): climb exit (`rel 152 → 159`), `hbt_tree_done` (height `0`),
    the epilogue (back to the saved `ra` = the trailer), and the trailer `li s3, 9; j 0x14b0`. -/
theorem gtree3_post (leaf : Nat) (hleaf : leaf < 4096) (u6 : MachineState)
    (hpc : u6.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 152))
    (hx2 : u6.getReg .x2 = SEL_BASE - 48#64) (hx19 : u6.getReg .x19 = 0#64)
    (hx20 : u6.getReg .x20 = BitVec.ofNat 64 leaf) (hx24 : u6.getReg .x24 = 0#64)
    (hra : u6.getMem (SEL_BASE - 48#64) = 0x28b8#64) :
    ∃ u10, Steps signImage u6 12 12 u10 ∧ u10.pc = 0x14b0#64 ∧ u10.getReg .x19 = 9#64 ∧
      u10.getReg .x2 = SEL_BASE ∧
      u10.getReg .x22 = u6.getMem (SEL_BASE - 48#64 + 8#64) ∧ u10.getReg .x23 = u6.getMem (SEL_BASE - 48#64 + 16#64) ∧
      u10.getReg .x24 = u6.getMem (SEL_BASE - 48#64 + 24#64) ∧ u10.getReg .x25 = u6.getMem (SEL_BASE - 48#64 + 32#64) ∧
      RegsPreserved [.x1, .x2, .x19, .x22, .x23, .x24, .x25] u6 u10 ∧ (∀ a, u10.getMem a = u6.getMem a) := by
  obtain ⟨u7, hstG, hpc7, hregs7, hmem7⟩ := hbtClimbExit0 BuildTree.htBuildTreeLayout_sign leaf hleaf u6
    hpc hx19 hx20 hx24
  obtain ⟨u8, hstH, hpc8, hregs8, hmem8⟩ := BuildTree.hbtTreeDone_spec BuildTree.htBuildTreeLayout_sign 0 u7 hpc7
    (by rw [hregs7 .x19 (by simp), hx19]) (by rw [hregs7 .x24 (by simp), hx24])
  have hm68 : ∀ a, u8.getMem a = u6.getMem a := fun a => by rw [hmem8, hmem7]
  obtain ⟨u9, hstI, hpc9, hu9_1, hu9_2, hu9_22, hu9_23, hu9_24, hu9_25, hregs9, hmem9⟩ :=
    BuildTree.hbtEpilogue_spec BuildTree.htBuildTreeLayout_sign SEL_BASE (by decide) (by decide) (by decide)
      u8 hpc8 (by rw [hregs8 .x2 (by simp), hregs7 .x2 (by simp), hx2])
  have hpc9' : u9.pc = 0x28b8#64 := by rw [hpc9, hm68, hra]; decide
  have hstJ := symRun_reloc tSymTrl tIndepTrl tcTrl u9 hpc9' trivial
  set u10 := tSymTrl.res.st.toState u9 (tSymTrl.res.pc.eval u9 + (0x28b8#64 - 0x1000#64)) with hu10
  have hregs10 : RegsPreserved [.x19] u9 u10 := SymState.regsPreserved tPresTrl u9 _
  have hmem10 : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil tMemNilTrl u9 _
  refine ⟨u10, Steps.of_eq (((hstG.trans hstH).trans hstI).trans hstJ) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u10, SymState.toState_pc, tSymTrl.res, E.eval]; decide
  · simp [u10, tSymTrl.res, RegFile.get, E.eval]
  · rw [hregs10 .x2 (by decide), hu9_2]
  · rw [hregs10 .x22 (by decide), hu9_22, hm68]
  · rw [hregs10 .x23 (by decide), hu9_23, hm68]
  · rw [hregs10 .x24 (by decide), hu9_24, hm68]
  · rw [hregs10 .x25 (by decide), hu9_25, hm68]
  · intro rg hrg
    rw [hregs10 rg (not_mem_of_sub hrg (by decide)), hregs9 rg (not_mem_of_sub hrg (by decide)),
      hregs8 rg (by simp), hregs7 rg (by simp)]
  · intro a; rw [hmem10, hmem9, hm68]

/-- **Layer `3` (gate carry).** From `gtree` (`pc = 0x2850`, `s1 = 3`) with the top table in `TBL`: the auth path
    `topAuthOf tbl leaf` is copied into `NARR[AB..AB + 8]` (no query), the target leaf runs `leafSkipM` (its revealed
    chain nodes into `NARR`), and the trailer returns to word `300` with `s3 = 9`. Simulates `htLayerSignG … 3`. -/
theorem gtree3 (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (tree leaf sI : Nat)
    (v : WotsDigits) (hleaf : leaf < 2 ^ htHeight 3) (hpres : leaf < htN 3) (hsI : sI = step1Idx 3 v)
    (hv : wotsValid 3 v) (u : MachineState) (hpc : u.pc = 0x2850#64) (hstat : SignStatic sk msg u)
    (htbl : GcTable.TblAt u tbl)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase 3)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 3)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight 3))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase 3))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL 3)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL 3, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (htLayerSignG (skSeedOf sk) tbl 3 tree leaf (htVf v)) (TREE_STEPS_G 3)
      (fun t r c => TreePostG 3 leaf sI u t r c) := by
  have hsp : u.getReg .x2 = SEL_BASE := hstat.sp
  have hleaf512 : leaf < 512 := hleaf
  have hsI' : sI < htL 3 := hsI ▸ step1Idx_lt 3 v
  obtain ⟨u4, hstA4, hpc4, hu4_1, hr_u4, hm_u4, hnarr4⟩ :=
    gtree3_preA tbl leaf hleaf512 u hpc htbl hx8 hx9 hx20
  have hu4_2 : u4.getReg .x2 = SEL_BASE := by rw [hr_u4 .x2 (by decide), hsp]
  obtain ⟨u5, hst45, hpc5, hu5_2, hu5_17, hu5_19, hu5_22', hregs5, hf0', hf8', hf16', hf24', hf32', hmE⟩ :=
    gtree3_preB u4 hpc4 hu4_2
  have hstAE : Steps signImage u 204 204 u5 := Steps.of_eq (hstA4.trans hst45) rfl rfl
  have hu5_22 : u5.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hu5_22', hr_u4 .x20 (by decide), hx20]
  have hr_u5 : ∀ rg, rg ∉ ([.x1, .x2, .x5, .x6, .x7, .x14, .x15, .x16, .x17, .x19, .x22, .x28] : List Reg) →
      u5.getReg rg = u.getReg rg := fun rg hrg => by
    rw [hregs5 rg (not_mem_of_sub hrg (by decide)), hr_u4 rg (not_mem_of_sub hrg (by decide))]
  have hf0 : u5.getMem (SEL_BASE - 48#64) = 0x28b8#64 := hf0'.trans hu4_1
  have hf8 : u5.getMem (SEL_BASE - 48#64 + 8#64) = u.getReg .x22 := hf8'.trans (hr_u4 .x22 (by decide))
  have hf16 : u5.getMem (SEL_BASE - 48#64 + 16#64) = u.getReg .x23 := hf16'.trans (hr_u4 .x23 (by decide))
  have hf24 : u5.getMem (SEL_BASE - 48#64 + 24#64) = u.getReg .x24 := hf24'.trans (hr_u4 .x24 (by decide))
  have hf32 : u5.getMem (SEL_BASE - 48#64 + 32#64) = u.getReg .x25 := hf32'.trans (hr_u4 .x25 (by decide))
  have hm_u_u5 : ∀ a : Word, (a.toNat < 0x3000 + 32 * 171 ∨ 0x3000 + 32 * 179 + 24 ≤ a.toNat) →
      (a.toNat < SEL_LO - 48 ∨ SEL_LO ≤ a.toNat) → u5.getMem a = u.getMem a := fun a h1 h2 => by
    rw [hmE a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h2),
      hm_u4 a h1]
  have hhiR : ∀ r ∈ ([(SEL_LO - 48, SEL_LO)] : List (Nat × Nat)), 0x46c0 ≤ r.1 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; unfold SEL_LO; omega
  have hnarr5 : ∀ h < 9, NarrAt u5 (171 + h) (merkleNodeOf (tbl h ((leaf / 2 ^ h) ^^^ 1))) := fun h hh => by
    have hj : 171 + h < N_NARR := by unfold N_NARR; omega
    exact narrAt_of_memEq_hi hj hmE hhiR (hnarr4 h hh)
  have hsk0 : u5.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 := by
    rw [hm_u_u5 _ (by decide) (by decide)]; exact hstat.seed.1
  have hsk1 : u5.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
    rw [hm_u_u5 _ (by decide) (by decide)]; exact hstat.seed.2
  have hN5 : u5.getMem (BuildTree.htNAddr 3) = BitVec.ofNat 64 (htN 3) := by
    rw [hm_u_u5 _ (by decide) (by decide)]
    have h := hstat.ht 3 (by decide)
    simp only at h
    rw [← BuildTree.htNAddr_eq_table 3 (by decide)]; exact h.2.2.2.2.2.2.2.2.2.2.1
  have hct5 : u5.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI := by
    rw [hm_u_u5 _ (by decide) (by decide)]; exact hctr
  have hdig5 : ∀ ci < htL 3, (u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci := by
    intro ci hci
    have hci24 : ci < 24 := lt_of_lt_of_le hci (by decide)
    have hd := digits_toNat ci hci24
    have hal : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat ≤ (ADDR_DIGITS + BitVec.ofNat 64 ci).toNat := by
      simp only [alignToDword, BitVec.toNat_and]; exact Nat.and_le_left
    rw [getByte_of_getMem (hm_u_u5 _ (by left; omega) (by left; unfold SEL_LO; omega)), hdig ci hci]; rfl
  have hcfg : (∀ ci < htL 3, chainIdxNat 3 (14 + htOthBase 3) sI ci < N_NARR) ∧
      (∀ a b, a < htL 3 → b < htL 3 →
        chainIdxNat 3 (14 + htOthBase 3) sI a = chainIdxNat 3 (14 + htOthBase 3) sI b → a = b) ∧
      (∀ ci < htL 3, ∀ h < 9, chainIdxNat 3 (14 + htOthBase 3) sI ci ≠ 171 + h) := by
    have hs := hsI'
    simp only [htL, htOthBase, N_NARR] at hs ⊢
    refine ⟨fun ci hci => ?_, fun a b ha hb h => ?_, fun ci hci h hh => ?_⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · unfold chainIdxNat at h; split_ifs at h <;> omega
    · unfold chainIdxNat; split_ifs <;> omega
  obtain ⟨hcLt, hcInj, hcDisj⟩ := hcfg
  have hleafS := BuildTree.hbtLeafSkip_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) 3 tree leaf
    (14 + htOthBase 3) sI (htVf v) SEL_BASE (by decide) rfl (by omega) hpres (by decide) (by decide) (by decide)
    hcLt hcInj (by simp [htOthBase]) (by simp only [htL] at hsI'; omega) (fun ci hci => htVf_le hv ci hci) u5 hpc5 hu5_2
    (by rw [hr_u5 .x9 (by decide), hx9]) (by rw [hr_u5 .x18 (by decide), hx18])
    (by rw [hr_u5 .x20 (by decide), hx20]) (by rw [hr_u5 .x21 (by decide), hx21]) hu5_22
    (by rw [hr_u5 .x26 (by decide), hx26]) (by rw [hr_u5 .x27 (by decide), hx27])
    hu5_17 hsk0 hsk1 hN5 hct5 hdig5
  unfold htLayerSignG
  rw [if_neg (by decide)]
  refine (SimRun.steps_then hstAE (SimRun.bind hleafS (m₂ := 12)
    (P₂ := fun _ sv _ (t : MachineState) (r : (Node × Node) × List Node × List Node) (c : ExecCost) =>
      r = ((0, 0), topAuthOf tbl leaf, sv) ∧ c = ⟨12, 12, 0, 0⟩ ∧ TreeCoreG 3 sI u t r)
    (fun u6 sv c1 hP _ => ?_))).conseq
    (by simp only [TREE_STEPS_G, L3_TREE_STEPS, if_neg (Nat.lt_irrefl 3)]; omega) ?_
  · obtain ⟨⟨hu6_pc, hlenS, _, _, _, _, hu6_24, _, hregs6, hhigh6, hnarr6, hch6⟩, _, _⟩ := hP
    -- the frame `[sp - 48, sp - 8)` survives the leaf (its fine footprint avoids it)
    have hfr6 : ∀ a : Word, a.toNat + 8 ≤ SEL_LO - 8 → SEL_LO - 48 ≤ a.toNat → u6.getMem a = u5.getMem a := by
      intro a h1 h2
      apply hhigh6 a (by unfold SEL_LO at h1 h2; omega)
      intro rng hrng
      simp only [BuildTree.hbtLeafFineMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      have hsel : SEL_BASE.toNat = SEL_LO := rfl
      rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; unfold SEL_LO at *; omega)
    obtain ⟨u10, hstP, hpc10, hu10_19, hu10_2, hu10_22, hu10_23, hu10_24, hu10_25, hregs10, hmem10⟩ :=
      gtree3_post leaf (by omega) u6 hu6_pc (by rw [hregs6 .x2 (by decide), hu5_2])
        (by rw [hregs6 .x19 (by decide), hu5_19]) (by rw [hregs6 .x20 (by decide), hr_u5 .x20 (by decide), hx20])
        hu6_24 (by rw [hfr6 _ (by decide) (by decide)]; exact hf0)
    refine (SimRun.of_steps_val ((0, 0), topAuthOf tbl leaf, sv) hstP).conseq le_rfl ?_
    rintro t r c ⟨rfl, rfl, rfl⟩ _
    refine ⟨rfl, rfl, hpc10, fun h => absurd h (by decide), topAuthOf_length tbl leaf, hlenS,
      fun ci hci => narrAt_of_eq hmem10 (hch6 ci hci), fun h hh => ?_, ?_, ?_⟩
    · -- the auth path, copied from `TBL` before the leaf ran
      have hh9 : h < 9 := hh
      rw [show 139 + htAuthBase 3 + h = 171 + h from rfl, topAuthOf_getD' tbl leaf h hh9]
      have hj : 171 + h < N_NARR := by unfold N_NARR; omega
      exact narrAt_of_eq hmem10
        (hnarr6.narrAt hj (fun ⟨ci, hci, hci'⟩ => hcDisj ci hci h hh9 hci'.symm) (hnarr5 h hh9))
    · -- registers: only `ra` and `ht_build_tree`'s clobbers change
      intro rg hrg
      by_cases h2 : rg = .x2
      · subst h2; rw [hu10_2, hsp]
      by_cases h19 : rg = .x19
      · subst h19; rw [hu10_19, hx19]; rfl
      by_cases h22 : rg = .x22
      · subst h22; rw [hu10_22, hfr6 _ (by decide) (by decide)]; exact hf8
      by_cases h23 : rg = .x23
      · subst h23; rw [hu10_23, hfr6 _ (by decide) (by decide)]; exact hf16
      by_cases h24 : rg = .x24
      · subst h24; rw [hu10_24, hfr6 _ (by decide) (by decide)]; exact hf24
      by_cases h25 : rg = .x25
      · subst h25; rw [hu10_25, hfr6 _ (by decide) (by decide)]; exact hf32
      have h1 : rg ≠ .x1 := fun h => hrg (by simp [h])
      have hrg' : rg ∉ BuildTree.htBuildTreeClob := fun h => hrg (List.mem_cons_of_mem _ h)
      have h17 : rg ≠ .x17 := fun h => hrg' (by subst h; decide)
      have hnotB : rg ∉ BuildTree.hbtBodyClob := BuildTree.hbtBodyClob_of_htBuildTreeClob rg hrg' h1 h2 h22 h23 h24 h25
      rw [hregs10 rg (by simp [h1, h2, h19, h22, h23, h24, h25]), hregs6 rg hnotB]
      apply hr_u5 rg
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h17 rfl).elim | exact (h19 rfl).elim
        | exact (h22 rfl).elim | exact (hrg' (by decide)).elim
    · -- memory: `NARR[171..179]`, the frame, the leaf scratch and chain slots
      intro a ha
      have hnar := ha (narrRng (139 + htAuthBase 3) (139 + htAuthBase 3 + htHeight 3 - 1)) (by simp [treeMem])
      have hsel := ha (SEL_LO - 48, SEL_LO) (by simp [treeMem])
      simp only [narrRng, htAuthBase, htHeight] at hnar
      rw [hmem10, leafSkipFrame_memEq hsI' hhigh6 hnarr6 a ha, hm_u_u5 a (by omega) hsel]
  · rintro t r c ⟨c', ⟨u6, sv, c1, c2, ⟨_, hcs1, hcc1⟩, _, ⟨rfl, rfl, hcore⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨hcore, ?_, ?_⟩
    · simp only [ExecCost.add, TREE_STEPS_G, L3_TREE_STEPS, if_neg (Nat.lt_irrefl 3)]; omega
    · simp only [ExecCost.add, TREE_CYCLES_G, L3_TREE_CYCLES, if_neg (Nat.lt_irrefl 3)]; omega

/-- The layer tree call (`gtree`, word `1556`): layers `0..2` take the `bne` to `ht_build_tree` (`treeTopM`); layer `3`
    is `gtree3`. -/
theorem htTreeG (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (l tree leaf sI : Nat)
    (v : WotsDigits) (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hv : wotsValid l v) (u : MachineState) (hpc : u.pc = 0x2850#64)
    (hstat : SignStatic sk msg u) (htbl : GcTable.TblAt u tbl) (hx1 : u.getReg .x1 = 0x14b0#64)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (htLayerSignG (skSeedOf sk) tbl l tree leaf (htVf v)) (TREE_STEPS_G l)
      (fun t r c => TreePostG l leaf sI u t r c) := by
  by_cases hm : l < 3
  · have hstA := symRun_reloc tSymGtA tIndepGtA tcGtA u hpc trivial
    set u1 := tSymGtA.res.st.toState u (tSymGtA.res.pc.eval u + (0x2850#64 - 0x1000#64)) with hu1
    have hpc1 : u1.pc = AutoLayout.SG_PC_ht_build_tree := by
      simp only [u1, SymState.toState_pc, tSymGtA.res, E.eval, CmpOp.eval, hx9]
      interval_cases l <;> decide
    have hregs1 : RegsPreserved [.x5] u u1 := SymState.regsPreserved tPresGtA u _
    have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilGtA u _
    have hk : ∀ rg, rg ≠ .x5 → u1.getReg rg = u.getReg rg := fun rg h => hregs1 rg (by simp [h])
    obtain ⟨hh1, hh2, _, _, _, _, hob, hab, habN, _⟩ := ht_cfg l hl
    have hsp : u1.getReg .x2 = SEL_BASE := (hk .x2 (by decide)).trans hstat.sp
    have hsI' : sI < htL l := hsI ▸ step1Idx_lt l v
    have hN : u1.getMem (BuildTree.htNAddr l) = BitVec.ofNat 64 (htN l) := by
      have h := hstat.ht l hl
      simp only at h
      rw [hmem1, ← BuildTree.htNAddr_eq_table l hl]; exact h.2.2.2.2.2.2.2.2.2.2.1
    have hsp_al : (u1.getReg .x2).toNat % 8 = 0 := by rw [hsp]; decide
    have hsp_lo : 0x6000 ≤ (u1.getReg .x2).toNat - 48 := by rw [hsp]; decide
    have hsp_hi : (u1.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [hsp]; decide
    have hvf : ∀ ci < htL l, htVf v ci ≤ htW l - 1 ∧
        (u1.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci :=
      fun ci hci => ⟨htVf_le hv ci hci, by rw [getByte_of_getMem (hmem1 _), hdig ci hci]; rfl⟩
    have hpc' : ∀ t : MachineState, t.pc = u1.getReg .x1 &&& ~~~1#64 → t.pc = 0x14b0#64 := fun t ht => by
      rw [ht, hk .x1 (by decide), hx1]; decide
    have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    unfold htLayerSignG
    rw [if_pos hmg, BuildTree.treeTopM_eq_treeTopHM]
    refine (SimRun.steps_then hstA (BuildTree.htBuildTreeMerged_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) l
      tree (htHeight l) (14 + htOthBase l) (139 + htAuthBase l) sI (some leaf) (some (htVf v)) hl (by omega) hh1 hh2
      (fun tl htl => by cases htl; exact hleaf) (fun tl htl => by cases htl; exact hpres) u1 hpc1 hsp_al hsp_lo
      hsp_hi ((hk .x8 (by decide)).trans hx8) ((hk .x9 (by decide)).trans hx9) ((hk .x18 (by decide)).trans hx18)
      ((hk .x19 (by decide)).trans hx19) ((hk .x20 (by decide)).trans hx20) ((hk .x21 (by decide)).trans hx21)
      ((hk .x26 (by decide)).trans hx26) ((hk .x27 (by decide)).trans hx27)
      ((hmem1 _).trans hstat.seed.1) ((hmem1 _).trans hstat.seed.2) hN
      (fun tl htl => ⟨hsI', hob, hab, habN, (hmem1 _).trans hctr, htVf v, rfl, hvf⟩))).conseq
      (by simp only [TREE_STEPS_G, if_pos hm, tSymGtA.res]; omega) ?_
    rintro t r c ⟨c', ⟨⟨hpcT, hch, _, hregs, hframe, htgt⟩, hcs, hcc⟩, _, rfl⟩ _
    obtain ⟨hl1, hl2, hn1, hn2⟩ := htgt leaf rfl
    refine ⟨⟨hpc' t hpcT, fun _ => hch, hl1, hl2, hn1, hn2,
      (hregs1.mono (by decide)).trans hregs (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h),
      fun a ha => (hbtFrame_memEq hl hsI' hsp hframe a ha).trans (hmem1 a)⟩, ?_, ?_⟩
    · simp only [ExecCost.add, TREE_STEPS_G, if_pos hm, tSymGtA.res]; omega
    · simp only [ExecCost.add, TREE_CYCLES_G, if_pos hm, tSymGtA.res]; omega
  · have hl3 : l = 3 := by omega
    subst hl3
    exact gtree3 sk msg tbl tree leaf sI v hleaf hpres hsI hv u hpc hstat htbl hx8 hx9 hx18 hx19 hx20 hx21 hx26 hx27
      hctr hdig

/-! ### 9. One layer -/

def LAYER_STEPS_G (l : Nat) : Nat := 89 + 485 * htMaxCtr l + TREE_STEPS_G l
def LAYER_CYCLES_G (l : Nat) : Nat :=
  92 + (561 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l + TREE_CYCLES_G l
def LAYER_FAIL_CYCLES (l : Nat) : Nat :=
  68 + (561 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l

/-- Registers the HT phase may change (`sp`, `s6..s9` are kept). -/
def htClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x26, .x27, .x28, .x29, .x30, .x31]

/-- What an accepted layer leaves behind (state after the loop tail). -/
def LayerOk (l remPos ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (t : MachineState) : Prop :=
  t.pc = (if l + 1 < 4 then 0x1390#64 else 0x14c0#64) ∧ t.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧
  t.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧ (l + 1 < 4 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  ctr < htMaxCtr l ∧
  t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  NarrAt t (9 + l) (r.2.2.getD (step1Idx l v) 0) ∧
  (∀ j < htL l - 1, NarrAt t (14 + htOthBase l + j) ((removeAt (step1Idx l v) r.2.2).getD j 0)) ∧
  (∀ h < htHeight l, NarrAt t (139 + htAuthBase l + h) (r.2.1.getD h 0))

theorem memEq_layer {l : Nat} {r : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r s t)
    (hsub : ∀ x ∈ r, x ∈ layerMem l) : MemEqOutside (layerMem l) s t :=
  BgsOwnerBase.memEq_sub h fun x hx => ⟨x, hsub x hx, le_rfl, le_rfl⟩

/-- One layer's footprint avoids the top table `[0x20000, 0x28000)`. -/
theorem layerMem_tbl (l : Nat) (hl : l < 4) : ∀ r ∈ layerMem l, r.2 ≤ 0x20000 ∨ 0x28000 ≤ r.1 := by
  interval_cases l <;> decide

theorem htLayerG (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (pos l remPos : Nat)
    (cur : Node × Node) (hl : l < 4) (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l)
    (s : MachineState) (hpc : s.pc = 0x1390#64) (hstat : SignStatic sk msg s) (htbl : GcTable.TblAt s tbl)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (htLayerMG (skSeedOf sk) tbl (wcTgt tbl pos) l remPos cur) (LAYER_STEPS_G l)
      (fun t o c => c.steps ≤ LAYER_STEPS_G l ∧
        c.cycles ≤ (match o with | none => LAYER_FAIL_CYCLES l | some _ => LAYER_CYCLES_G l) ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2710#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpow⟩ := ht_cfg l hl
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have hleaf : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  obtain ⟨u1, hst1, hpc1, hregs1, hmem1, h1x8, h1x9, h1x18, h1x19, h1x20, h1x21, h1x26, h1x27, htail1, hpat1⟩ :=
    htPre sk msg tbl pos l remPos cur hl hpos hrp s hpc hstat htbl hx3 hx4 hch
  have hstat1 : SignStatic sk msg u1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1
    (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  have h1x4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hregs1 .x4 (by decide)).trans hx4
  have hS := hwSearch sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) cur (wcTgt tbl pos) hl (by omega)
    (htMaxCtr l) 0 u1 (htMaxCtr_pos l) (by omega) hpc1 hstat1 h1x3 h1x8 h1x9 h1x21 htail1 hpat1
  unfold htLayerMG
  refine (SimRun.steps_then hst1 (SimRun.bind hS (m₂ := 21 + TREE_STEPS_G l)
    (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
      (c : ExecCost) =>
      c.steps ≤ 21 + TREE_STEPS_G l ∧
      c.cycles ≤ (match o with | none => 0 | some _ => 24 + TREE_CYCLES_G l) ∧
      RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
      match o with
      | none => t.pc = 0x2710#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun t found c₁ hP _ => ?_))).conseq (by unfold LAYER_STEPS_G; omega) ?_
  · obtain ⟨_, _, hregsT, hmemT, hm⟩ := hP
    have hregs_sT : RegsPreserved htClob s t := hregs1.trans hregsT (by decide) (by decide)
    have hmem_sT : MemEqOutside (layerMem l) s t :=
      (memEq_layer (l := l) hmem1 (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp [layerMem])).trans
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
        hwOk sk msg l ctr (step1Idx l v) hl
          (lt_of_lt_of_le hctr (le_trans (htMaxCtr_le l) (by norm_num))) t hpcT hstatT htx3 htx8 htx11
      have hstat2 : SignStatic sk msg u2 :=
        hstatT.of_memEqOutside (hregs2 .x2 (by decide)) hmem2 (staticFree_okMem l hl)
      have htbl2 : GcTable.TblAt u2 tbl :=
        tblAt_of_memEq (tblAt_of_memEq htbl hmem_sT (layerMem_tbl l hl)) hmem2 (by
          intro r hr
          simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (left; dsimp only; omega))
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
      have hT := htTreeG sk msg tbl l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (step1Idx l v) v hl hleaf
        hpres rfl hv u2 hpc2 hstat2 htbl2 hu2x1 hu2x8 hu2x9 ((hk .x18 (by decide) (by decide)).trans h1x18)
        ((hk .x19 (by decide) (by decide)).trans h1x19) ((hk .x20 (by decide) (by decide)).trans h1x20) hu2x21
        ((hk .x26 (by decide) (by decide)).trans h1x26) ((hk .x27 (by decide) (by decide)).trans h1x27)
        hu2c48 hdig2
      refine (SimRun.steps_then hst2 (SimRun.bind hT (m₂ := 4)
        (P₂ := fun t3 r _ (t4 : MachineState)
          (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
          c = ⟨4, 4, 0, 0⟩ ∧ o = some (ctr, v, r) ∧ LayerOk l remPos ctr v r t4 ∧
          RegsPreserved [.x3, .x4, .x5] t3 t4 ∧ (∀ a, t4.getMem a = t3.getMem a))
        (fun t3 r c3 hP3 _ => ?_))).conseq (by omega) ?_
      · obtain ⟨⟨hpc3, hch3, hl1, hl2, hn1, hn2, hregs3, hmem3⟩, _, _⟩ := hP3
        have hx3_3 : t3.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), htx3]
        obtain ⟨t4, hst4, hpc4, hx3_4, hx4_4, hregs4, hmem4⟩ := htTail l hl t3 hpc3 hx3_3
        refine (SimRun.of_steps_val (some (ctr, v, r)) hst4).conseq le_rfl ?_
        rintro t' o' c' ⟨rfl, rfl, rfl⟩ _
        have hsI := step1Idx_lt l v
        refine ⟨rfl, rfl, ⟨hpc4, hx3_4, ?_, fun h => BuildTree.ChildAt.of_eq (hch3 (by omega)) hmem4, hctr, ?_, hl1,
          hl2, ?_, ?_, fun h hh => narrAt_of_eq hmem4 (hn2 h hh)⟩, hregs4, hmem4⟩
        · rw [hx4_4, hregs3 .x18 (by decide), hk .x18 (by decide) (by decide), h1x18]
        · rw [hmem4, hmem3 _ ?_, hu2ctr]
          rw [bv_ofNat_toNat_of_lt (by omega)]
          exact treeMem_gap l _ (by omega) (by omega)
        · have h := hn1 (step1Idx l v) hsI
          unfold chainIdxNat at h
          rw [if_pos rfl] at h
          exact narrAt_of_eq hmem4 h
        · intro j hj
          exact narrAt_of_eq hmem4 (narr_removeAt hl2 hsI hn1 j hj)
      · rintro t4 o c ⟨c', ⟨t3, r, c3, c4, ⟨⟨_, _, _, _, _, _, hregs3, hmem3⟩, hcs3, hcc3⟩, _,
          ⟨rfl, rfl, hok, hregs4, hmem4⟩, _, rfl⟩, _, rfl⟩ _
        refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, ?_, ?_, hok⟩
        · have r23 : RegsPreserved htClob t t3 := hregs2.trans hregs3 (by decide) (by decide)
          exact (hregs_sT.trans r23 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (by decide)
        · intro a ha
          rw [hmem4, memEq_layer hmem3 (by intro x hx; simp [layerMem, hx]) a ha,
            memEq_layer hmem2 (by intro x hx; simp [layerMem, hx]) a ha, hmem_sT a ha]
  · rintro t o c ⟨c', ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨by simp only [ExecCost.add]; unfold LAYER_STEPS_G; omega, ?_, hregs, hmem, hm⟩
    rcases o with _ | ⟨ctr, v, r⟩
    · simp only [ExecCost.add] at hcc2 ⊢; unfold LAYER_FAIL_CYCLES; omega
    · simp only [ExecCost.add] at hcc2 ⊢; unfold LAYER_CYCLES_G; omega

/-! ### 10. The layer loop -/

/-- Everything the HT phase may write: scratch, `DIGITS`, `CTRS[1..6]`, the `ht_build_tree` stack frame, and the
    HT `NARR` slots `8..11`, `61..140`, `144..180`. -/
def htMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1388), (0x1600, 0x1740), (0x2800, 0x2980),
   (0x2a00, 0x2a80), (SEL_LO - 48, SEL_LO), narrRng 9 12, narrRng 59 138, narrRng 143 179]

theorem staticFree_htMem : ∀ r ∈ htMem, StaticFree r := by
  intro r hr
  simp only [htMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [StaticFree, SEL_LO]; omega)

theorem layerMem_sub (l : Nat) (hl : l < 4) : ∀ x ∈ layerMem l, ∃ y ∈ htMem, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  interval_cases l <;> decide

theorem layerMem_disj (l : Nat) (hl : l < 4) (k : Nat)
    (hk : k < 9 + l ∨ (59 ≤ k ∧ k < 14 + htOthBase l) ∨ (143 ≤ k ∧ k < 139 + htAuthBase l)) :
    ∀ r ∈ layerMem l, r.2 ≤ 0x3000 + 32 * k ∨ 0x3000 + 32 * k + 24 ≤ r.1 := by
  obtain ⟨hh1, _, hL2, _, hob45, hab4, _, _, habN, hstepO, hstepA, _, hob125, hab41, _⟩ := ht_cfg l hl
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
  pc : s.pc = if l < 4 then 0x1390#64 else 0x14c0#64
  st : SignStatic sk msg s
  gp : s.getReg .x3 = BitVec.ofNat 64 l
  tp : s.getReg .x4 = BitVec.ofNat 64 remPos
  rp : remPos = pos / 2 ^ htBitOffset l
  child : l < 4 → BuildTree.ChildAt s cur.1 cur.2
  len1 : s1s.length = l
  len2 : oths.length = htOthBase l - 45
  len3 : auths.length = htAuthBase l - 4
  len4 : ctrs.length = l
  n1 : ∀ j < l, NarrAt s (9 + j) (s1s.getD j 0)
  n2 : ∀ j < htOthBase l - 45, NarrAt s (59 + j) (oths.getD j 0)
  n3 : ∀ j < htAuthBase l - 4, NarrAt s (143 + j) (auths.getD j 0)
  c : ∀ j < l, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) =
      BitVec.ofNat 64 (ctrs.reverse.getD j 0 % htWireRadix j) ∧
    ctrs.reverse.getD j 0 < htMaxCtr j

theorem HtInv.step {sk : SecretKey} {msg : Message} {pos l remPos : Nat} {cur : Node × Node}
    {s1s oths auths : List Node} {ctrs : List Nat} {s t : MachineState} (hl : l < 4) (ctr : Nat)
    (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (hinv : HtInv sk msg pos l remPos cur s1s oths auths ctrs s) (hstat : SignStatic sk msg t)
    (hmem : MemEqOutside (layerMem l) s t) (hok : LayerOk l remPos ctr v r t) :
    HtInv sk msg pos (l + 1) (remPos / 2 ^ htHeight l) r.1 (s1s ++ [r.2.2.getD (step1Idx l v) 0])
      (oths ++ removeAt (step1Idx l v) r.2.2) (auths ++ r.2.1) (ctr :: ctrs) t := by
  obtain ⟨hpcT, hx3T, hx4T, hchT, hctrT, hctrsT, hl1, hl2, hn8, hnO, hnA⟩ := hok
  obtain ⟨hh1, _, hL2, _, hob45, hab4, _, _, habN, hstepO, hstepA, hstepB, _, _, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  have hsI := step1Idx_lt l v
  have hrlen : (removeAt (step1Idx l v) r.2.2).length = htL l - 1 := by
    rw [length_removeAt _ _ (by omega), hl2]
  have keep : ∀ k nd, (k < 9 + l ∨ (59 ≤ k ∧ k < 14 + htOthBase l) ∨ (143 ≤ k ∧ k < 139 + htAuthBase l)) →
      NarrAt s k nd → NarrAt t k nd := fun k nd hk h =>
    BgsOwnerBase.narrAt_keep (by unfold N_NARR; omega) hmem (layerMem_disj l hl k hk) h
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
    by_cases hjl : j < htOthBase l - 45
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len2]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n2 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len2]; omega), hinv.len2]
      have h := hnO (j - (htOthBase l - 45)) (by omega)
      rwa [show 14 + htOthBase l + (j - (htOthBase l - 45)) = 59 + j by omega] at h
  · intro j hj
    by_cases hjl : j < htAuthBase l - 4
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len3]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n3 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len3]; omega), hinv.len3]
      have h := hnA (j - (htAuthBase l - 4)) (by omega)
      rwa [show 139 + htAuthBase l + (j - (htAuthBase l - 4)) = 143 + j by omega] at h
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
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x14c0#64 ∧
      s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4 ∧
      (∀ l < 4, NarrAt t (9 + l) (s1s.getD l 0)) ∧ (∀ j < 80, NarrAt t (59 + j) (oths.getD j 0)) ∧
      (∀ j < 37, NarrAt t (143 + j) (auths.getD j 0)) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) =
          BitVec.ofNat 64 (ctrs.getD l 0 % htWireRadix l) ∧
        ctrs.getD l 0 < htMaxCtr l)

def htStepsRemG : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_STEPS_G (D_LAYERS - (rem + 1)) + htStepsRemG rem

def htCyclesRemG : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_CYCLES_G (D_LAYERS - (rem + 1)) + htCyclesRemG rem

def htFailCyclesRemG : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let l := D_LAYERS - (rem + 1)
      if rem = 0 then LAYER_FAIL_CYCLES l
      else max (LAYER_FAIL_CYCLES l) (LAYER_CYCLES_G l + htFailCyclesRemG rem)

/-- The HT footprint avoids the top table `[0x20000, 0x28000)`. -/
theorem htMem_tbl : ∀ r ∈ htMem, r.2 ≤ 0x20000 ∨ 0x28000 ≤ r.1 := by decide

theorem htLoopG (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (pos : Nat) (hpos : pos < POS_LIMIT)
    (s0 : MachineState) (htbl0 : GcTable.TblAt s0 tbl) :
    ∀ (rem : Nat), rem ≤ D_LAYERS → ∀ (remPos : Nat) (cur : Node × Node) (s1s oths auths : List Node)
      (ctrs : List Nat) (s : MachineState),
      HtInv sk msg pos (D_LAYERS - rem) remPos cur s1s oths auths ctrs s →
      MemEqOutside htMem s0 s → RegsPreserved htClob s0 s →
      SimRun signImage s (signHtLoopEG (skSeedOf sk) tbl (wcTgt tbl pos) rem remPos cur s1s oths auths ctrs)
        (htStepsRemG rem)
        (fun t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRemG rem ∧
          c.cycles ≤ (match res with | Sum.inl _ => htFailCyclesRemG rem | Sum.inr _ => htCyclesRemG rem)) := by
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
      fun l hl => hinv.c l hl⟩, by simp [htStepsRemG], by simp [htCyclesRemG]⟩
    · rw [hinv.len2]; rfl
    · rw [hinv.len3]; rfl
  | succ rem ih =>
    intro hrem remPos cur s1s oths auths ctrs s hinv hmem0 hregs0
    rw [signHtLoopEG_succ]
    have hl : D_LAYERS - (rem + 1) < 4 := by unfold D_LAYERS; omega
    have hrem' : D_LAYERS - rem = D_LAYERS - (rem + 1) + 1 := by unfold D_LAYERS at hrem ⊢; omega
    have hpc : s.pc = 0x1390#64 := by rw [hinv.pc, if_pos hl]
    have htbl : GcTable.TblAt s tbl := tblAt_of_memEq htbl0 hmem0 htMem_tbl
    have hL := htLayerG sk msg tbl pos (D_LAYERS - (rem + 1)) remPos cur hl hpos hinv.rp s hpc hinv.st htbl hinv.gp
      hinv.tp (hinv.child hl)
    refine (SimRun.bind hL (m₂ := htStepsRemG rem)
      (P₂ := fun _ o _ t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRemG rem ∧
        match o with
        | none => c.cycles = 0 ∧ ∃ l', res = Sum.inl l'
        | some _ => (rem = 0 → ∃ y, res = Sum.inr y) ∧
            c.cycles ≤ (match res with | Sum.inl _ => htFailCyclesRemG rem | Sum.inr _ => htCyclesRemG rem))
      (fun t o c₁ hP _ => ?_)).conseq (by simp only [htStepsRemG]; omega) ?_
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
        exact ⟨⟨hstatT, hmem0t, hregs0t, hpcT, hl, hx3T, by rw [hx4T, hinv.rp]; rfl⟩, by simp, rfl, ⟨_, rfl⟩⟩
      · have hinv' := HtInv.step hl ctr v r hinv hstatT hmemL hm
        rw [← hrem'] at hinv'
        by_cases hr0 : rem = 0
        · subst hr0
          have h4 : D_LAYERS - 0 = 4 := rfl
          rw [h4] at hinv'
          refine (SimRun.of_steps_val (Sum.inr (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - 1) v) 0],
            oths ++ removeAt (step1Idx (D_LAYERS - 1) v) r.2.2, auths ++ r.2.1, (ctr :: ctrs).reverse))
            (Steps.refl t)).conseq (by simp [htStepsRemG]) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          have hpc' := hinv'.pc
          rw [if_neg (by decide)] at hpc'
          refine ⟨⟨hinv'.st, hmem0t, hregs0t, hpc', hinv'.len1, ?_, ?_, by rw [List.length_reverse, hinv'.len4],
            hinv'.n1, fun j hj => hinv'.n2 j (by decide +revert), fun j hj => hinv'.n3 j (by decide +revert),
            fun l' hl' => hinv'.c l' hl'⟩, by simp [htStepsRemG], fun _ => ⟨_, rfl⟩, by simp [htCyclesRemG]⟩
          · rw [hinv'.len2]; rfl
          · rw [hinv'.len3]; rfl
        · refine (ih (by omega) _ _ _ _ _ _ t hinv' hmem0t hregs0t).conseq le_rfl ?_
          rintro u res c ⟨hpost, hcs, hcc⟩ _
          exact ⟨hpost, hcs, fun h => absurd h hr0, hcc⟩
    · rintro t res c ⟨t₁, o, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hpost, hcs2, hcc2⟩, _, rfl⟩ _
      refine ⟨hpost, by simp only [ExecCost.add, htStepsRemG]; omega, ?_⟩
      rcases o with _ | _
      · obtain ⟨hc0, _, hres⟩ := hcc2
        subst hres
        simp only [ExecCost.add, htFailCyclesRemG] at hcc1 ⊢
        rw [hc0, Nat.add_zero]
        split_ifs <;> omega
      · obtain ⟨hrz, hcc2'⟩ := hcc2
        rcases res with l' | y
        · have hr0 : rem ≠ 0 := fun h => by obtain ⟨y, hy⟩ := hrz h; cases hy
          simp only [ExecCost.add, htFailCyclesRemG, hr0, ↓reduceIte] at hcc1 hcc2' ⊢
          omega
        · simp only [ExecCost.add, htCyclesRemG] at hcc1 hcc2' ⊢; omega

/-! ### 11. The HT phase -/

/-- `CTRS[1 + l]` in the `TablesAndCtrs` spelling. -/
theorem ctrs_cell (l : Nat) : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l)) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]

/-- Gate-carry bounds of the HT phase (layer `3`: one `leafSkipM` leaf plus the `gtree` / `gl3` stubs). -/
def HT_STEPS_G : Nat := 1 + htStepsRemG D_LAYERS
def HT_CYCLES_G : Nat := 1 + htCyclesRemG D_LAYERS
def HT_FAIL_CYCLES_G : Nat := 1 + htFailCyclesRemG D_LAYERS

/-- **HT phase of `_start` (gate carry)** (`signCode[227..304)` with the `gtree` / `gl3` stubs): from `li gp, 0`
    (`pc = 0x138c`, the end of the forest phase, `tp = pos`, the merged forest children `cur` in `CHILD`, the top
    table `tbl` in `TBL`) the machine lockstep-simulates
    `signHtLoopEG (skSeedOf sk) tbl (wcTgt tbl pos) 4 pos cur [] [] [] []`.
    A failing layer `l` ends at `memo_reject` with `gp = l`, `tp = memoIdx l pos`; success ends at `call pack_sig`
    (`0x14c0`) with the `4 + 80 + 37` HT nodes in `NARR` (layer `3`'s auth path `topAuthOf tbl leaf` in
    `NARR[171..179]`) and the four HT counters, reduced modulo the wire radix, in `CTRS[1..4]`. `SignStatic` is kept;
    memory changes only inside `htMem` (disjoint from `TBL`), registers only inside `htClob`. -/
theorem ht_specG (sk : SecretKey) (msg : Message) (pos : Nat) (cur : Node × Node) (tbl : Nat → Nat → BitVec 256)
    (hpos : pos < POS_LIMIT) (s : MachineState) (hpc : s.pc = 0x138c#64) (hstat : SignStatic sk msg s)
    (htbl : GcTable.TblAt s tbl) (htp : s.getReg .x4 = BitVec.ofNat 64 pos) (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (signHtLoopEG (skSeedOf sk) tbl (wcTgt tbl pos) D_LAYERS pos cur [] [] [] []) HT_STEPS_G
      (fun t res c => HtPost sk msg pos s t res ∧ c.steps ≤ HT_STEPS_G ∧
        c.cycles ≤ (match res with | Sum.inl _ => HT_FAIL_CYCLES_G | Sum.inr _ => HT_CYCLES_G)) := by
  have hst := symRun_reloc tSymLi tIndepLi tcLi s hpc trivial
  set s1 := tSymLi.res.st.toState s (tSymLi.res.pc.eval s + (0x138c#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved tPresLi s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilLi s _
  have hinv : HtInv sk msg pos (D_LAYERS - D_LAYERS) pos cur [] [] [] [] s1 := by
    rw [show D_LAYERS - D_LAYERS = 0 from rfl]
    refine ⟨?_, hstat.of_memEqOutside (ranges := []) (hregs1 .x2 (by decide)) (fun a _ => hmem1 a) (by simp), ?_,
      (hregs1 .x4 (by decide)).trans htp, by simp [htBitOffset], fun _ => BuildTree.ChildAt.of_eq hch hmem1,
      rfl, rfl, rfl, rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by decide +revert),
      fun j hj => absurd hj (by decide +revert), fun j hj => absurd hj (by omega)⟩
    · simp only [s1, SymState.toState_pc, tSymLi.res, E.eval]; decide
    · simp [s1, tSymLi.res, RegFile.get, E.eval]
  have hL := htLoopG sk msg tbl pos hpos s htbl D_LAYERS le_rfl pos cur [] [] [] [] s1 hinv (fun a _ => hmem1 a)
    (hregs1.mono (by decide))
  refine (SimRun.steps_then hst hL).conseq (le_of_eq (by rw [show tSymLi.res.steps = 1 from rfl]; rfl)) ?_
  rintro t res c ⟨c', ⟨hpost, hcs, hcc⟩, _, rfl⟩ _
  have e1 : tSymLi.res.steps = 1 := rfl
  have e2 : tSymLi.res.cycles = 1 := rfl
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add, HT_STEPS_G, e1]; omega
  · rcases res with l' | y <;> simp only [ExecCost.add, HT_FAIL_CYCLES_G, HT_CYCLES_G, e2] at hcc ⊢ <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.SignHt
