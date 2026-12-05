import ShrincsGolfCandidate.Bgs4.CarryMachine.Dispatch
import ShrincsGolfCandidate.Bgs4.CarryScheme
import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.CarryMachine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSkip
import ShrincsGolfCandidate.Bgs4.CarryMachine.BuildOneLeaf
import ShrincsGolfCandidate.Bgs4.Machine.SigCodec

/-!
# `S = 2,892 B` signer: the hypertree phase of `_start` (`SignHt.lean`)

`signCode[214..301)` (`0x1358..0x14b4`):

- word `214` `li gp, 0`;
- `sign_ht_loop` (word `215`): `HT_PARAMS[gp]` (`s3 = h`, `s10 = L`, `s11 = w - 1`, `s5 = radix`), `s4 = leaf`,
  `s2 = tree`, `s1 = gp`, `s6 = leaf ^^^ 1`, `call ht_build_one_leaf` (`sibLeafM`), `s6 = auth0Carry l (merkleNodeOf sib)`,
  `HBUF w1..w7 ← tree, lo128(CHILD[0]), lo128(CHILD[1]), 0, 0`, `s1 = w0` base, `s0 = 0`;
- `sign_hwots_loop` (word `265`): `w0 ← s1 | s0 << 24`, `ecall` (`H_wots`), `call decode_wots`,
  `beqz a0, next`, `beq a2, s6, ok`, `s0 += 1`, `blt s0, s5, loop`, `j memo_reject`;
- `sign_hwots_ok` (word `282`): `CTRS[6] ← step1Idx`, `CTRS[1 + gp] ← ctr`, `s5 = OB`, `s0 = AB`, `s1 = gp`,
  `call ht_build_tree`, `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`; falls through to `call pack_sig` (word `301`).

Main result: `ht_spec` (lockstep against `Scheme.signHtLoopE … 4 pos cur [] [] [] []`).
-/

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.SignHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.CarryMachine.SignStart
open ShrincsGolfCandidate.Bgs4.CarryMachine.BuildOneLeaf
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

variable {cache : TopCache.Table}

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 0. `decode_wots` cost parameters (updated to match `CodebookHelpers.decodeWots_spec`) -/

def DW_MAX_STEPS : Nat := 320
def DW_MAX_CYCLES : Nat := 500

/-! ### 1. Code slices and blocks -/

/-- `signCode[i, i + n)`. -/
def hb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block tSymLi := symRun {} (hb 214 1) 0x1000#64 4
shrincs_block tSymPre1 := symRun {} (hb 215 16) 0x1000#64 25
shrincs_block tSymPre2 := symRun {} (hb 232 33) 0x1000#64 45
shrincs_block tSymW := symRun {} (hb 265 9) 0x1000#64 14
shrincs_block tSymMv := symRun {} (hb 275 1) 0x1000#64 4
shrincs_block tSymBr1 := symRun {} (hb 277 1) 0x1000#64 4
shrincs_block tSymBr2 := symRun {} (hb 278 1) 0x1000#64 4
shrincs_block tSymJWr := symRun {} (hb 279 1) 0x1000#64 4
shrincs_block tSymJNo := symRun {} (hb 280 1) 0x1000#64 4
shrincs_block tSymNoneA := symRun {} ((signStubs.drop 0).take 2) 0x1000#64 6
shrincs_block tSymNoneB := symRun {} ((signStubs.drop 2).take 4) 0x1000#64 8
shrincs_block tSymNoneC := symRun {} ((signStubs.drop 6).take 3) 0x1000#64 7
shrincs_block tSymNoneF := symRun {} ((signStubs.drop 9).take 1) 0x1000#64 4
shrincs_block tSymWrA := symRun {} ((signStubs.drop 10).take 2) 0x1000#64 6
shrincs_block tSymWrB := symRun {} ((signStubs.drop 12).take 4) 0x1000#64 8
shrincs_block tSymLoopJ := symRun {} ((signStubs.drop 16).take 1) 0x1000#64 4
shrincs_block tSymFailJ := symRun {} ((signStubs.drop 17).take 1) 0x1000#64 4
shrincs_block tSymOk1 := symRun {} (hb 282 6) 0x1000#64 10
shrincs_block tSymOkJ := symRun {} (hb 288 1) 0x1000#64 4
shrincs_block tSymStore := symRun {} ((signStubs.drop 18).take 4) 0x1000#64 8
shrincs_block tSymOk2 := symRun {} (hb 289 7) 0x1000#64 10
shrincs_block tSymPost := symRun {} (hb 297 4) 0x1000#64 8

theorem tIndepLi : allPcIndep (hb 214 1) = true := rfl
theorem tIndepPre1 : allPcIndep (hb 215 16) = true := rfl
theorem tIndepPre2 : allPcIndep (hb 232 33) = true := rfl
theorem tIndepW : allPcIndep (hb 265 9) = true := rfl
theorem tIndepMv : allPcIndep (hb 275 1) = true := rfl
theorem tIndepBr1 : allPcIndep (hb 277 1) = true := rfl
theorem tIndepBr2 : allPcIndep (hb 278 1) = true := rfl
theorem tIndepJWr : allPcIndep (hb 279 1) = true := rfl
theorem tIndepJNo : allPcIndep (hb 280 1) = true := rfl
theorem tIndepNoneA : allPcIndep ((signStubs.drop 0).take 2) = true := rfl
theorem tIndepNoneB : allPcIndep ((signStubs.drop 2).take 4) = true := rfl
theorem tIndepNoneC : allPcIndep ((signStubs.drop 6).take 3) = true := rfl
theorem tIndepNoneF : allPcIndep ((signStubs.drop 9).take 1) = true := rfl
theorem tIndepWrA : allPcIndep ((signStubs.drop 10).take 2) = true := rfl
theorem tIndepWrB : allPcIndep ((signStubs.drop 12).take 4) = true := rfl
theorem tIndepLoopJ : allPcIndep ((signStubs.drop 16).take 1) = true := rfl
theorem tIndepFailJ : allPcIndep ((signStubs.drop 17).take 1) = true := rfl
theorem tIndepOk1 : allPcIndep (hb 282 6) = true := rfl
theorem tIndepOkJ : allPcIndep (hb 288 1) = true := rfl
theorem tIndepStore : allPcIndep ((signStubs.drop 18).take 4) = true := rfl
theorem tIndepOk2 : allPcIndep (hb 289 7) = true := rfl
theorem tIndepPost : allPcIndep (hb 297 4) = true := rfl

theorem tPresLi : regFilePreserved [.x3] tSymLi.res.st.regs = true := rfl
theorem tPresPre1 : regFilePreserved [.x5, .x6, .x9, .x18, .x19, .x20, .x21, .x22, .x26, .x27]
    tSymPre1.res.st.regs = true := rfl
theorem tPresPre2 : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x22, .x28, .x29]
    tSymPre2.res.st.regs = true := rfl
theorem tPresW : regFilePreserved [.x5, .x6, .x10, .x11, .x12] tSymW.res.st.regs = true := rfl
theorem tPresMv : regFilePreserved [.x10] tSymMv.res.st.regs = true := rfl
theorem tPresBr1 : regFilePreserved [] tSymBr1.res.st.regs = true := rfl
theorem tPresBr2 : regFilePreserved [] tSymBr2.res.st.regs = true := rfl
theorem tPresJWr : regFilePreserved [] tSymJWr.res.st.regs = true := rfl
theorem tPresJNo : regFilePreserved [] tSymJNo.res.st.regs = true := rfl
theorem tPresNoneA : regFilePreserved [.x21] tSymNoneA.res.st.regs = true := rfl
theorem tPresNoneB : regFilePreserved [.x5, .x6, .x8] tSymNoneB.res.st.regs = true := rfl
theorem tPresNoneC : regFilePreserved [.x8] tSymNoneC.res.st.regs = true := rfl
theorem tPresNoneF : regFilePreserved [] tSymNoneF.res.st.regs = true := rfl
theorem tPresWrA : regFilePreserved [.x21] tSymWrA.res.st.regs = true := rfl
theorem tPresWrB : regFilePreserved [.x5, .x8] tSymWrB.res.st.regs = true := rfl
theorem tPresLoopJ : regFilePreserved [] tSymLoopJ.res.st.regs = true := rfl
theorem tPresFailJ : regFilePreserved [] tSymFailJ.res.st.regs = true := rfl
theorem tPresOk1 : regFilePreserved [.x5, .x6] tSymOk1.res.st.regs = true := rfl
theorem tPresOkJ : regFilePreserved [] tSymOkJ.res.st.regs = true := rfl
theorem tPresStore : regFilePreserved [.x6, .x8] tSymStore.res.st.regs = true := rfl
theorem tPresOk2 : regFilePreserved [.x5, .x6, .x8, .x9, .x21] tSymOk2.res.st.regs = true := rfl
theorem tPresPost : regFilePreserved [.x3, .x4, .x5] tSymPost.res.st.regs = true := rfl

theorem tMemNilLi : tSymLi.res.st.mem = [] := rfl
theorem tMemNilPre1 : tSymPre1.res.st.mem = [] := rfl
theorem tMemNilMv : tSymMv.res.st.mem = [] := rfl
theorem tMemNilBr1 : tSymBr1.res.st.mem = [] := rfl
theorem tMemNilBr2 : tSymBr2.res.st.mem = [] := rfl
theorem tMemNilJWr : tSymJWr.res.st.mem = [] := rfl
theorem tMemNilJNo : tSymJNo.res.st.mem = [] := rfl
theorem tMemNilNoneA : tSymNoneA.res.st.mem = [] := rfl
theorem tMemNilNoneB : tSymNoneB.res.st.mem = [] := rfl
theorem tMemNilNoneC : tSymNoneC.res.st.mem = [] := rfl
theorem tMemNilNoneF : tSymNoneF.res.st.mem = [] := rfl
theorem tMemNilWrA : tSymWrA.res.st.mem = [] := rfl
theorem tMemNilWrB : tSymWrB.res.st.mem = [] := rfl
theorem tMemNilLoopJ : tSymLoopJ.res.st.mem = [] := rfl
theorem tMemNilFailJ : tSymFailJ.res.st.mem = [] := rfl
theorem tMemNilOkJ : tSymOkJ.res.st.mem = [] := rfl
theorem tMemNilOk2 : tSymOk2.res.st.mem = [] := rfl
theorem tMemNilPost : tSymPost.res.st.mem = [] := rfl

theorem tcLi : CodeAt signImage 0x1358#64 (hb 214 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre1 : CodeAt signImage 0x135c#64 (hb 215 16) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcChbol : CodeAt signImage 0x139c#64 (hb 231 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre2 : CodeAt signImage 0x13a0#64 (hb 232 33) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcW : CodeAt signImage 0x1424#64 (hb 265 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcEcall : CodeAt signImage 0x1448#64 (hb 274 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcMv : CodeAt signImage 0x144c#64 (hb 275 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCdw : CodeAt signImage 0x1450#64 (hb 276 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr1 : CodeAt signImage 0x1454#64 (hb 277 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr2 : CodeAt signImage 0x1458#64 (hb 278 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJWr : CodeAt signImage 0x145c#64 (hb 279 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJNo : CodeAt signImage 0x1460#64 (hb 280 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcNoneA : CodeAt signImage 0x2bac#64 ((signStubs.drop 0).take 2) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 0 2 (by decide)
theorem tcNoneB : CodeAt signImage 0x2bb4#64 ((signStubs.drop 2).take 4) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 2 4 (by decide)
theorem tcNoneC : CodeAt signImage 0x2bc4#64 ((signStubs.drop 6).take 3) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 6 3 (by decide)
theorem tcNoneF : CodeAt signImage 0x2bd0#64 ((signStubs.drop 9).take 1) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 9 1 (by decide)
theorem tcWrA : CodeAt signImage 0x2bd4#64 ((signStubs.drop 10).take 2) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 10 2 (by decide)
theorem tcWrB : CodeAt signImage 0x2bdc#64 ((signStubs.drop 12).take 4) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 12 4 (by decide)
theorem tcLoopJ : CodeAt signImage 0x2bec#64 ((signStubs.drop 16).take 1) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 16 1 (by decide)
theorem tcFailJ : CodeAt signImage 0x2bf0#64 ((signStubs.drop 17).take 1) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 17 1 (by decide)
theorem tcOk1 : CodeAt signImage 0x1468#64 (hb 282 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOkJ : CodeAt signImage 0x1480#64 (hb 288 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcStore : CodeAt signImage 0x2bf4#64 ((signStubs.drop 18).take 4) :=
  CodeAt.sub CarryMachine.CodeAt.codeAt_SG_stubs 18 4 (by decide)
theorem tcOk2 : CodeAt signImage 0x1484#64 (hb 289 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCbt : CodeAt signImage 0x14a0#64 (hb 296 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPost : CodeAt signImage 0x14a4#64 (hb 297 4) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_htLoop : Machine.AutoLayout.SG_PC_sign_ht_loop = 0x135c#64 := rfl
theorem pc_hwLoop : Machine.AutoLayout.SG_PC_sign_hwots_loop = 0x1424#64 := rfl
theorem pc_hwOk : Machine.AutoLayout.SG_PC_sign_hwots_ok = 0x1468#64 := rfl
theorem pc_memoReject : Machine.AutoLayout.SG_PC_memo_reject = 0x28a4#64 := rfl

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
    match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryT, htCarryT0, htCarryT1]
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
  cases xs <;> rfl

theorem getD_htAuthStrip' (l : Nat) (xs : List Node) (j : Nat) (hpos : 0 < xs.length) :
    (htAuthStrip l xs).getD j 0 = if j = 0 then auth0Strip l (xs.getD 0 0) else xs.getD j 0 := by
  cases xs with
  | nil => simp at hpos
  | cons a rest =>
    cases j with
    | zero => rfl
    | succ j' => rfl

theorem narrCarryLayer_htAuth0 (l : Nat) (hl : l < 4) :
    Machine.SigCodec.narrCarryLayer (141 + htAuthBase l) = some l := by
  interval_cases l <;> decide

theorem narrCarryLayer_htAuth_pos (l h : Nat) (hl : l < 4) (h0 : 0 < h) (hh : h < htHeight l) :
    Machine.SigCodec.narrCarryLayer (141 + htAuthBase l + h) = none := by
  interval_cases l <;>
    (simp only [htAuthBase, htHeight] at h0 hh ⊢;
     unfold Machine.SigCodec.narrCarryLayer; rw [if_neg (by omega)];
     unfold merkleCarryLayer; split <;> first | rfl | omega)

theorem narrAtSign_htAuth {t : MachineState} {l : Nat} {auth : List Node} (hl : l < 4)
    (hlen : auth.length = htHeight l)
    (hauth : ∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (auth.getD h 0) ∧ InMerkle (auth.getD h 0)) :
    ∀ h < htHeight l, Machine.SigCodec.NarrAtSign t (141 + htAuthBase l + h) ((htAuthStrip l auth).getD h 0) := by
  intro h hh
  have hpos : 0 < auth.length := by omega
  rw [getD_htAuthStrip' l auth h hpos]
  unfold Machine.SigCodec.NarrAtSign
  by_cases hz : h = 0
  · subst hz
    simp only [Nat.add_zero, ↓reduceIte, narrCarryLayer_htAuth0 l hl]
    exact ⟨auth.getD 0 0, (hauth 0 hh).2, rfl, (hauth 0 hh).1⟩
  · simp only [hz, ↓reduceIte, narrCarryLayer_htAuth_pos l h hl (by omega) hh]
    exact (hauth h hh).1

/-! ### 3. The ideal layer body -/

/-- One HT layer of `signHtLoopE` (sibling leaf carry, counter search, then the layer tree), without recursion. -/
def htLayerM (cache : TopCache.Table) (skSeed : BitVec 128) (l remPos : Nat) (cur : Node × Node) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let leaf := remPos % 2 ^ htHeight l
  let tree := remPos / 2 ^ htHeight l
  let sibAns ← sibLeafM skSeed l tree (leaf ^^^ 1)
  let targetCarry := auth0Carry l (merkleNodeOf sibAns.1)
  let found ← resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
    (decodeHWotsCarry l) targetCarry (htWireRadix l) HT_CANDS (htMaxCtr l) 0 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← CarryScheme.layerSignM cache skSeed l tree leaf (htVf vHt)
      pure (some (ctrL, vHt, r))

theorem signHtLoopE_succ (skSeed : BitVec 128) (rem remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) :
    CarryScheme.signHtLoopE cache skSeed (rem + 1) remPos cur s1s oths auths ctrs =
      (htLayerM cache skSeed (D_LAYERS - (rem + 1)) remPos cur >>= fun o =>
        match o with
        | none => pure (Sum.inl (D_LAYERS - (rem + 1)))
        | some (ctrL, vHt, r) =>
            CarryScheme.signHtLoopE cache skSeed rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) r.1
              (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
              (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) r.2.2)
              (auths ++ htAuthStrip (D_LAYERS - (rem + 1)) r.2.1) (ctrL :: ctrs)) := by
  simp only [CarryScheme.signHtLoopE, htLayerM, bind_assoc]
  congr 1; funext sibAns
  congr 1; funext found
  rcases found with _ | ⟨ctrL, vHt⟩
  · simp only [pure_bind]
  · simp only [bind_assoc, pure_bind]

/-! ### 4. One `H_wots` trial (`sign_hwots_loop` → `beqz a0` + `beq a2, s6`) -/

def hwClobT : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30, .x31]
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

theorem hwTrial (sk : SecretKey) (msg : Message) (l tree leaf ctr targetCarry : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) (htc : targetCarry < htCarryT l) (s : MachineState)
    (hpc : s.pc = 0x1424#64) (hstat : SignStatic cache sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx9 : s.getReg .x9 = hwBase l leaf cur)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 targetCarry) (htail : HbufTail s tree cur) :
    SimRun signImage s (hQuery (wireHWots l tree leaf ctr cur.1 cur.2)) (14 + DW_MAX_STEPS)
      (fun t ans c =>
        c.steps ≤ 14 + DW_MAX_STEPS ∧ c.cycles ≤ 14 + DW_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES ∧
        RegsPreserved hwClobT s t ∧ MemEqOutside hwMem s t ∧
        match decodeHWotsCarry l ans with
        | none => t.pc = 0x1460#64
        | some (v, c0) =>
            if c0 = targetCarry then
              t.pc = 0x1468#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
              ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i
            else t.pc = 0x145c#64) := by
  have hTlt : htCarryT l < 2 ^ 64 := by interval_cases l <;> decide
  have hst1 := symRun_reloc tSymW tIndepW tcW s hpc trivial
  set s1 := tSymW.res.st.toState s (tSymW.res.pc.eval s + (0x1424#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1448#64 := by simp only [s1, SymState.toState_pc, tSymW.res, E.eval]; decide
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
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 4136#64 by decide, hmt _ (by decide), htail.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 4144#64 by decide, hmt _ (by decide), htail.2.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 4152#64 by decide, hmt _ (by decide), htail.2.2.2.2.2.2]; rfl
  have hPreHash := SimRun.steps_then hst1 (SimRun.of_hash hfE hs1_x5 hvalid hquery)
  refine (SignHMsg.SimRun.then_steps_var (M := 4 + DW_MAX_STEPS) hPreHash ?_).conseq
    (by simp only [tSymW.res]; omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  set s2 := writeHash s1 ans
  have hpc2 : s2.pc = 0x144c#64 := by rw [writeHash_pc, hpc1]; decide
  have hw := writeHash_getMem_words s1 ans
  rw [hs1_x12] at hw
  -- `mv a0, gp`
  have hst3 := symRun_reloc tSymMv tIndepMv tcMv s2 hpc2 trivial
  set s3 := tSymMv.res.st.toState s2 (tSymMv.res.pc.eval s2 + (0x144c#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x1450#64 := by simp only [s3, SymState.toState_pc, tSymMv.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved tPresMv s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tMemNilMv s2 _
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 l := by
    simp [s3, tSymMv.res, RegFile.get, E.eval, s2, hregs1 .x3 (by decide), hx3]
  -- `call decode_wots`
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x1454#64).setPC Machine.AutoLayout.SG_PC_decode_wots) :=
    Steps.of_jal_ra_code tcCdw 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x1454#64).setPC Machine.AutoLayout.SG_PC_decode_wots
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
  have hstat4 : SignStatic cache sk msg s4 :=
    hstat.of_memEqOutside hs4_x2 hm24
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  obtain ⟨t5, n5, c5, hst5, hn5, hc5, hdw⟩ :=
    decodeWots_spec CarryMachine.CodeAt.codeAt_decodeWots_sign l hl ans s4 rfl ((hs4r .x10 (by decide)).trans hs3_x10) hstat4.ht
      ((hs4m _).trans hw.1) ((hs4m _).trans hw.2.1) ((hs4m _).trans hw.2.2.1)
  obtain ⟨hpc5, hfound5, hnone5, hregs5, hmem5⟩ := hdw
  have hpc5' : t5.pc = 0x1454#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s3 :=
    (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans hregs3
      (fun _ h => h) (by decide)
  have r2 : RegsPreserved [.x1] s3 s4 :=
    (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have r12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s4 := r1.trans r2 (by decide) (by decide)
  have r5 : RegsPreserved hwClobT s t5 := r12.trans hregs5 (by decide) (by decide)
  have hm5 : MemEqOutside hwMem s t5 := fun a ha => by
    rw [hmem5 a (fun r hr => by simp [decodeWotsMem] at hr; subst hr; exact ha _ (by simp [hwMem])),
      hm24 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [hwMem]))]
  -- `beqz a0, sign_hwots_next`
  have hst6 := symRun_reloc tSymBr1 tIndepBr1 tcBr1 t5 hpc5' trivial
  set t6 := tSymBr1.res.st.toState t5 (tSymBr1.res.pc.eval t5 + (0x1454#64 - 0x1000#64))
  have hregs6 : RegsPreserved [] t5 t6 := SymState.regsPreserved tPresBr1 t5 _
  have hmem6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil tMemNilBr1 t5 _
  cases hcar : decodeHWotsCarry l ans with
  | none =>
    have h10 := hnone5 hcar
    have hpc6 : t6.pc = 0x1460#64 := by
      simp only [t6, SymState.toState_pc, tSymBr1.res, E.eval, CmpOp.eval, h10]; decide
    refine ⟨1 + 1 + n5 + 1, 1 + 1 + c5 + 1, t6, by unfold DW_MAX_STEPS; omega,
      Steps.of_eq (hst3.trans (hj4.trans (hst5.trans hst6)))
        (by rw [show tSymMv.res.steps = 1 from rfl, show tSymBr1.res.steps = 1 from rfl]; omega)
        (by rw [show tSymMv.res.cycles = 1 from rfl, show tSymBr1.res.cycles = 1 from rfl]; omega),
      ?_, ?_, r5.trans hregs6 (fun _ h => h) (by simp), fun a ha => (hmem6 a).trans (hm5 a ha), hpc6⟩
    · simp only [ExecCost.add, tSymW.res, DW_MAX_STEPS]; omega
    · simp only [ExecCost.add, tSymW.res, blocks_wireHWots, DW_MAX_CYCLES]; omega
  | some vc =>
    obtain ⟨v0, c0⟩ := vc
    obtain ⟨h10, h11, h12, hdig⟩ := hfound5 v0 c0 hcar
    have hc0lt : c0 < htCarryT l := decodeHWotsCarry_carry_lt hcar
    have hpc6 : t6.pc = 0x1458#64 := by
      simp only [t6, SymState.toState_pc, tSymBr1.res, E.eval, CmpOp.eval, h10]; decide
    -- `beq a2, s6, sign_hwots_ok`
    have hst7 := symRun_reloc tSymBr2 tIndepBr2 tcBr2 t6 hpc6 trivial
    set t7 := tSymBr2.res.st.toState t6 (tSymBr2.res.pc.eval t6 + (0x1458#64 - 0x1000#64))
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
    refine ⟨1 + 1 + n5 + 1 + 1, 1 + 1 + c5 + 1 + 1, t7, by unfold DW_MAX_STEPS; omega,
      Steps.of_eq (hst3.trans (hj4.trans (hst5.trans (hst6.trans hst7))))
        (by rw [show tSymMv.res.steps = 1 from rfl, show tSymBr1.res.steps = 1 from rfl,
                show tSymBr2.res.steps = 1 from rfl]; omega)
        (by rw [show tSymMv.res.cycles = 1 from rfl, show tSymBr1.res.cycles = 1 from rfl,
                show tSymBr2.res.cycles = 1 from rfl]; omega),
      ?_, ?_, (r5.trans hregs6 (fun _ h => h) (by simp)).trans hregs7 (fun _ h => h) (by simp),
      fun a ha => (hmem7 a).trans ((hmem6 a).trans (hm5 a ha)), ?_⟩
    · simp only [ExecCost.add, tSymW.res, DW_MAX_STEPS]; omega
    · simp only [ExecCost.add, tSymW.res, blocks_wireHWots, DW_MAX_CYCLES]; omega
    · dsimp only
      split_ifs with heq
      · refine ⟨?_, by rw [hregs7 .x11 (by simp), hregs6 .x11 (by simp), h11], fun i hi => ?_⟩
        · simp only [t7, SymState.toState_pc, tSymBr2.res, E.eval, CmpOp.eval, ht6_12, ht6_22, heq,
            beq_self_eq_true, ↓reduceIte]; decide
        · rw [getByte_of_getMem (hmem7 _), getByte_of_getMem (hmem6 _)]; exact hdig i hi
      · simp only [t7, SymState.toState_pc, tSymBr2.res, E.eval, CmpOp.eval, ht6_12, ht6_22, hbeq, heq,
          decide_false, Bool.false_eq_true, ↓reduceIte]; decide

/-! ### 5. The residue-major counter search `sign_hwots_loop` against `resSearch` -/

def HW_ITER_STEPS : Nat := 26 + DW_MAX_STEPS
def HW_ITER_CYCLES : Nat := 25 + DW_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES

private theorem remu_res (r j : Nat) (hr : r < 278528) (hj : j < 7) :
    rv64_remu (BitVec.ofNat 64 (r + j * 278528)) 0x44000#64 = BitVec.ofNat 64 r := by
  have h0 : (0x44000#64 : Word) = BitVec.ofNat 64 278528 := rfl
  rw [h0, rv64_remu]
  split_ifs with hz
  · exfalso; exact absurd hz (by decide)
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem hwSymCounts :
    tSymJNo.res.steps ≤ 1 ∧ tSymJNo.res.cycles ≤ 1 ∧
    tSymNoneA.res.steps ≤ 2 ∧ tSymNoneA.res.cycles ≤ 2 ∧
    tSymNoneB.res.steps ≤ 4 ∧ tSymNoneB.res.cycles ≤ 4 ∧
    tSymNoneC.res.steps ≤ 3 ∧ tSymNoneC.res.cycles ≤ 3 ∧
    tSymNoneF.res.steps ≤ 1 ∧ tSymNoneF.res.cycles ≤ 1 ∧
    tSymLoopJ.res.steps ≤ 1 ∧ tSymLoopJ.res.cycles ≤ 1 ∧
    tSymFailJ.res.steps ≤ 1 ∧ tSymFailJ.res.cycles ≤ 1 ∧
    tSymJWr.res.steps ≤ 1 ∧ tSymJWr.res.cycles ≤ 1 ∧
    tSymWrA.res.steps ≤ 2 ∧ tSymWrA.res.cycles ≤ 2 ∧
    tSymWrB.res.steps ≤ 4 ∧ tSymWrB.res.cycles ≤ 7 := by decide

private theorem bv_dec_succ (f : Nat) (hf : f + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 (f + 1) + 0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 f := by
  rw [show (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
    bv_ofNat_add_neg_nat (by omega) hf, Nat.add_sub_cancel]

set_option maxRecDepth 100000 in
private theorem hwStepNone (l fuel' r j : Nat) (hr : r < htWireRadix l) (hj : j < HT_CANDS)
    (hfle : fuel' + 1 ≤ htMaxCtr l) (t : MachineState)
    (hpc : t.pc = 0x1460#64) (htx8 : t.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l))
    (htx21 : t.getReg .x21 = BitVec.ofNat 64 (fuel' + 1)) :
    (fuel' = 0 →
      ∃ tF, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymFailJ.res.steps)
        (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymFailJ.res.cycles) tF ∧
        tF.pc = 0x28a4#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a) ∧
    (∀ f'', fuel' = f'' + 1 →
      (j + 1 < HT_CANDS →
        ∃ tL, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymNoneB.res.steps + tSymLoopJ.res.steps)
          (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymNoneB.res.cycles + tSymLoopJ.res.cycles) tL ∧
          tL.pc = 0x1424#64 ∧ tL.getReg .x8 = BitVec.ofNat 64 (r + (j + 1) * htWireRadix l) ∧
          tL.getReg .x21 = BitVec.ofNat 64 (f'' + 1) ∧ RegsPreserved hwClob t tL ∧ ∀ a, tL.getMem a = t.getMem a) ∧
      (¬ j + 1 < HT_CANDS →
        (r + 1 < htWireRadix l →
          ∃ tL, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymNoneB.res.steps + tSymNoneC.res.steps + tSymLoopJ.res.steps)
            (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymNoneB.res.cycles + tSymNoneC.res.cycles + tSymLoopJ.res.cycles) tL ∧
            tL.pc = 0x1424#64 ∧ tL.getReg .x8 = BitVec.ofNat 64 (r + 1) ∧
            tL.getReg .x21 = BitVec.ofNat 64 (f'' + 1) ∧ RegsPreserved hwClob t tL ∧ ∀ a, tL.getMem a = t.getMem a) ∧
        (¬ r + 1 < htWireRadix l →
          ∃ tF, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymNoneB.res.steps + tSymNoneC.res.steps + tSymNoneF.res.steps)
            (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymNoneB.res.cycles + tSymNoneC.res.cycles + tSymNoneF.res.cycles) tF ∧
            tF.pc = 0x28a4#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a))) := by
  have hReq : htWireRadix l = 278528 := rfl
  have hKeq : HT_CANDS = 7 := rfl
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  have hdecF : (BitVec.ofNat 64 (fuel' + 1) + 0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 fuel' :=
    bv_dec_succ fuel' (lt_of_le_of_lt (hfle.trans hmax) (by norm_num))
  have hstJ0 := symRun_reloc tSymJNo tIndepJNo tcJNo t hpc trivial
  set t0 := tSymJNo.res.st.toState t (tSymJNo.res.pc.eval t + (0x1460#64 - 0x1000#64))
  have hpc0 : t0.pc = 0x2bac#64 := by simp only [t0, SymState.toState_pc, tSymJNo.res, E.eval]; decide
  have hregs0 : RegsPreserved [] t t0 := SymState.regsPreserved tPresJNo t _
  have hmem0 : ∀ a, t0.getMem a = t.getMem a := SymState.memEq_of_nil tMemNilJNo t _
  have ht0_21 : t0.getReg .x21 = BitVec.ofNat 64 (fuel' + 1) := (hregs0 .x21 (by simp)).trans htx21
  have ht0_8 : t0.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregs0 .x8 (by simp)).trans htx8
  have hstA := symRun_reloc tSymNoneA tIndepNoneA tcNoneA t0 hpc0 trivial
  set tA := tSymNoneA.res.st.toState t0 (tSymNoneA.res.pc.eval t0 + (0x2bac#64 - 0x1000#64))
  have hregsA : RegsPreserved [.x21] t0 tA := SymState.regsPreserved tPresNoneA t0 _
  have hmemA : ∀ a, tA.getMem a = t0.getMem a := SymState.memEq_of_nil tMemNilNoneA t0 _
  have htA_21 : tA.getReg .x21 = BitVec.ofNat 64 fuel' := by
    simp only [tA, SymState.toState_getReg, tSymNoneA.res, RegFile.get, E.eval, BinOp.eval, ht0_21]; exact hdecF
  have htA_8 : tA.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregsA .x8 (by decide)).trans ht0_8
  have hrA : RegsPreserved hwClob t tA := hregs0.trans hregsA (by simp) (by decide)
  have hmA : ∀ a, tA.getMem a = t.getMem a := fun a => (hmemA a).trans (hmem0 a)
  constructor
  · intro hf0; subst hf0
    have hpcA : tA.pc = 0x2bf0#64 := by
      simp only [tA, SymState.toState_pc, tSymNoneA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF]; decide
    have hstF := symRun_reloc tSymFailJ tIndepFailJ tcFailJ tA hpcA trivial
    set tF := tSymFailJ.res.st.toState tA (tSymFailJ.res.pc.eval tA + (0x2bf0#64 - 0x1000#64))
    exact ⟨tF, (hstJ0.trans hstA).trans hstF,
      by simp only [tF, SymState.toState_pc, tSymFailJ.res, E.eval]; decide,
      hrA.trans (SymState.regsPreserved tPresFailJ tA _) (fun _ h => h) (by simp),
      fun a => (SymState.memEq_of_nil tMemNilFailJ tA _ a).trans (hmA a)⟩
  · intro f'' hfs; subst hfs
    have hne0 : (BitVec.ofNat 64 (f'' + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hpcA : tA.pc = 0x2bb4#64 := by
      simp only [tA, SymState.toState_pc, tSymNoneA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF, hne0,
        Bool.false_eq_true, ↓reduceIte]; decide
    have hstB := symRun_reloc tSymNoneB tIndepNoneB tcNoneB tA hpcA trivial
    set tB := tSymNoneB.res.st.toState tA (tSymNoneB.res.pc.eval tA + (0x2bb4#64 - 0x1000#64))
    have hregsB : RegsPreserved [.x5, .x6, .x8] tA tB := SymState.regsPreserved tPresNoneB tA _
    have hmemB : ∀ a, tB.getMem a = tA.getMem a := SymState.memEq_of_nil tMemNilNoneB tA _
    have hrB : RegsPreserved hwClob t tB := hrA.trans hregsB (fun _ h => h) (by decide)
    have hmB : ∀ a, tB.getMem a = t.getMem a := fun a => (hmemB a).trans (hmA a)
    have haddB : BitVec.ofNat 64 (r + j * htWireRadix l) + 0x44000#64 =
        BitVec.ofNat 64 (r + (j + 1) * htWireRadix l) := by
      rw [show (0x44000#64 : Word) = BitVec.ofNat 64 278528 from rfl, bv_ofNat_add, hReq, Nat.succ_mul, Nat.add_assoc]
    have htB_8 : tB.getReg .x8 = BitVec.ofNat 64 (r + (j + 1) * htWireRadix l) := by
      simp only [tB, SymState.toState_getReg, tSymNoneB.res, RegFile.get, E.eval, BinOp.eval, htA_8]; exact haddB
    have htB_5 : tB.getReg .x5 = 0x44000#64 := by simp [tB, tSymNoneB.res, RegFile.get, E.eval]
    have htB_6 : tB.getReg .x6 = 0x1dc000#64 := by simp [tB, tSymNoneB.res, RegFile.get, E.eval]
    have hultB : BitVec.ult (BitVec.ofNat 64 (r + (j + 1) * htWireRadix l)) 0x1dc000#64 =
        decide (j + 1 < HT_CANDS) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by rw [hReq] at hr ⊢; rw [hKeq] at hj; omega)]
      have h1dc : (0x1dc000#64 : Word).toNat = 1949696 := rfl
      rw [h1dc]; rw [hReq] at hr ⊢; rw [hKeq] at hj ⊢
      by_cases h : j + 1 < 7 <;> simp [h] <;> omega
    constructor
    · intro hj'
      have hpcB : tB.pc = 0x2bec#64 := by
        simp only [tB, SymState.toState_pc, tSymNoneB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, haddB, hultB,
          hj', decide_true, ↓reduceIte]; decide
      have hstL := symRun_reloc tSymLoopJ tIndepLoopJ tcLoopJ tB hpcB trivial
      set tL := tSymLoopJ.res.st.toState tB (tSymLoopJ.res.pc.eval tB + (0x2bec#64 - 0x1000#64))
      exact ⟨tL, ((hstJ0.trans hstA).trans hstB).trans hstL,
        by simp only [tL, SymState.toState_pc, tSymLoopJ.res, E.eval]; decide,
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x8 (by simp), htB_8],
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x21 (by simp), hregsB .x21 (by decide), htA_21],
        hrB.trans (SymState.regsPreserved tPresLoopJ tB _) (fun _ h => h) (by simp),
        fun a => (SymState.memEq_of_nil tMemNilLoopJ tB _ a).trans (hmB a)⟩
    · intro hj'
      have hj6 : j = 6 := by rw [hKeq] at hj hj'; omega
      have hpcB : tB.pc = 0x2bc4#64 := by
        simp only [tB, SymState.toState_pc, tSymNoneB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, haddB, hultB,
          hj', decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hstC := symRun_reloc tSymNoneC tIndepNoneC tcNoneC tB hpcB trivial
      set tC := tSymNoneC.res.st.toState tB (tSymNoneC.res.pc.eval tB + (0x2bc4#64 - 0x1000#64))
      have hregsC : RegsPreserved [.x8] tB tC := SymState.regsPreserved tPresNoneC tB _
      have hmemC : ∀ a, tC.getMem a = tB.getMem a := SymState.memEq_of_nil tMemNilNoneC tB _
      have hrC : RegsPreserved hwClob t tC := hrB.trans hregsC (fun _ h => h) (by decide)
      have hmC : ∀ a, tC.getMem a = t.getMem a := fun a => (hmemC a).trans (hmB a)
      have hsubC : BitVec.ofNat 64 (r + (j + 1) * htWireRadix l) - 0x1dc000#64 + 1#64 =
          BitVec.ofNat 64 (r + 1) := by
        rw [hj6, hReq, show (0x1dc000#64 : Word) = BitVec.ofNat 64 (7 * 278528) from rfl,
          show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
          bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel, bv_ofNat_add]
      have htC_8 : tC.getReg .x8 = BitVec.ofNat 64 (r + 1) := by
        simp only [tC, SymState.toState_getReg, tSymNoneC.res, RegFile.get, E.eval, BinOp.eval, htB_8, htB_6]; exact hsubC
      have hultC : BitVec.ult (BitVec.ofNat 64 (r + 1)) 0x44000#64 = decide (r + 1 < htWireRadix l) := by
        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by rw [hReq] at hr; omega), hReq]; rfl
      constructor
      · intro hr'
        have hpcC : tC.pc = 0x2bec#64 := by
          simp only [tC, SymState.toState_pc, tSymNoneC.res, E.eval, BinOp.eval, CmpOp.eval, htB_8, htB_6, htB_5,
            hsubC, hultC, hr', decide_true, ↓reduceIte]; decide
        have hstL := symRun_reloc tSymLoopJ tIndepLoopJ tcLoopJ tC hpcC trivial
        set tL := tSymLoopJ.res.st.toState tC (tSymLoopJ.res.pc.eval tC + (0x2bec#64 - 0x1000#64))
        exact ⟨tL, (((hstJ0.trans hstA).trans hstB).trans hstC).trans hstL,
          by simp only [tL, SymState.toState_pc, tSymLoopJ.res, E.eval]; decide,
          by rw [SymState.regsPreserved tPresLoopJ tC _ .x8 (by simp), htC_8],
          by rw [SymState.regsPreserved tPresLoopJ tC _ .x21 (by simp), hregsC .x21 (by decide), hregsB .x21 (by decide), htA_21],
          hrC.trans (SymState.regsPreserved tPresLoopJ tC _) (fun _ h => h) (by simp),
          fun a => (SymState.memEq_of_nil tMemNilLoopJ tC _ a).trans (hmC a)⟩
      · intro hr'
        have hpcC : tC.pc = 0x2bd0#64 := by
          simp only [tC, SymState.toState_pc, tSymNoneC.res, E.eval, BinOp.eval, CmpOp.eval, htB_8, htB_6, htB_5,
            hsubC, hultC, hr', decide_false, Bool.false_eq_true, ↓reduceIte]; decide
        have hstF := symRun_reloc tSymNoneF tIndepNoneF tcNoneF tC hpcC trivial
        set tF := tSymNoneF.res.st.toState tC (tSymNoneF.res.pc.eval tC + (0x2bd0#64 - 0x1000#64))
        exact ⟨tF, (((hstJ0.trans hstA).trans hstB).trans hstC).trans hstF,
          by simp only [tF, SymState.toState_pc, tSymNoneF.res, E.eval]; decide,
          hrC.trans (SymState.regsPreserved tPresNoneF tC _) (fun _ h => h) (by simp),
          fun a => (SymState.memEq_of_nil tMemNilNoneF tC _ a).trans (hmC a)⟩

set_option maxRecDepth 100000 in
private theorem hwStepWrong (l fuel' r j : Nat) (hr : r < htWireRadix l) (hj : j < HT_CANDS)
    (hfle : fuel' + 1 ≤ htMaxCtr l) (t : MachineState)
    (hpc : t.pc = 0x145c#64) (htx8 : t.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l))
    (htx21 : t.getReg .x21 = BitVec.ofNat 64 (fuel' + 1)) :
    (fuel' = 0 →
      ∃ tF, Steps signImage t (tSymJWr.res.steps + tSymWrA.res.steps + tSymFailJ.res.steps)
        (tSymJWr.res.cycles + tSymWrA.res.cycles + tSymFailJ.res.cycles) tF ∧
        tF.pc = 0x28a4#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a) ∧
    (∀ f'', fuel' = f'' + 1 →
      (r + 1 < htWireRadix l →
        ∃ tL, Steps signImage t (tSymJWr.res.steps + tSymWrA.res.steps + tSymWrB.res.steps + tSymLoopJ.res.steps)
          (tSymJWr.res.cycles + tSymWrA.res.cycles + tSymWrB.res.cycles + tSymLoopJ.res.cycles) tL ∧
          tL.pc = 0x1424#64 ∧ tL.getReg .x8 = BitVec.ofNat 64 (r + 1) ∧
          tL.getReg .x21 = BitVec.ofNat 64 (f'' + 1) ∧ RegsPreserved hwClob t tL ∧ ∀ a, tL.getMem a = t.getMem a) ∧
      (¬ r + 1 < htWireRadix l →
        ∃ tF, Steps signImage t (tSymJWr.res.steps + tSymWrA.res.steps + tSymWrB.res.steps + tSymFailJ.res.steps)
          (tSymJWr.res.cycles + tSymWrA.res.cycles + tSymWrB.res.cycles + tSymFailJ.res.cycles) tF ∧
          tF.pc = 0x28a4#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a)) := by
  have hReq : htWireRadix l = 278528 := rfl
  have hKeq : HT_CANDS = 7 := rfl
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  have hdecF : (BitVec.ofNat 64 (fuel' + 1) + 0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 fuel' :=
    bv_dec_succ fuel' (lt_of_le_of_lt (hfle.trans hmax) (by norm_num))
  have hstJ0 := symRun_reloc tSymJWr tIndepJWr tcJWr t hpc trivial
  set t0 := tSymJWr.res.st.toState t (tSymJWr.res.pc.eval t + (0x145c#64 - 0x1000#64))
  have hpc0 : t0.pc = 0x2bd4#64 := by simp only [t0, SymState.toState_pc, tSymJWr.res, E.eval]; decide
  have hregs0 : RegsPreserved [] t t0 := SymState.regsPreserved tPresJWr t _
  have hmem0 : ∀ a, t0.getMem a = t.getMem a := SymState.memEq_of_nil tMemNilJWr t _
  have ht0_21 : t0.getReg .x21 = BitVec.ofNat 64 (fuel' + 1) := (hregs0 .x21 (by simp)).trans htx21
  have ht0_8 : t0.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregs0 .x8 (by simp)).trans htx8
  have hstA := symRun_reloc tSymWrA tIndepWrA tcWrA t0 hpc0 trivial
  set tA := tSymWrA.res.st.toState t0 (tSymWrA.res.pc.eval t0 + (0x2bd4#64 - 0x1000#64))
  have hregsA : RegsPreserved [.x21] t0 tA := SymState.regsPreserved tPresWrA t0 _
  have hmemA : ∀ a, tA.getMem a = t0.getMem a := SymState.memEq_of_nil tMemNilWrA t0 _
  have htA_21 : tA.getReg .x21 = BitVec.ofNat 64 fuel' := by
    simp only [tA, SymState.toState_getReg, tSymWrA.res, RegFile.get, E.eval, BinOp.eval, ht0_21]; exact hdecF
  have htA_8 : tA.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregsA .x8 (by decide)).trans ht0_8
  have hrA : RegsPreserved hwClob t tA := hregs0.trans hregsA (by simp) (by decide)
  have hmA : ∀ a, tA.getMem a = t.getMem a := fun a => (hmemA a).trans (hmem0 a)
  constructor
  · intro hf0; subst hf0
    have hpcA : tA.pc = 0x2bf0#64 := by
      simp only [tA, SymState.toState_pc, tSymWrA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF]; decide
    have hstF := symRun_reloc tSymFailJ tIndepFailJ tcFailJ tA hpcA trivial
    set tF := tSymFailJ.res.st.toState tA (tSymFailJ.res.pc.eval tA + (0x2bf0#64 - 0x1000#64))
    exact ⟨tF, (hstJ0.trans hstA).trans hstF,
      by simp only [tF, SymState.toState_pc, tSymFailJ.res, E.eval]; decide,
      hrA.trans (SymState.regsPreserved tPresFailJ tA _) (fun _ h => h) (by simp),
      fun a => (SymState.memEq_of_nil tMemNilFailJ tA _ a).trans (hmA a)⟩
  · intro f'' hfs; subst hfs
    have hne0 : (BitVec.ofNat 64 (f'' + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hpcA : tA.pc = 0x2bdc#64 := by
      simp only [tA, SymState.toState_pc, tSymWrA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF, hne0,
        Bool.false_eq_true, ↓reduceIte]; decide
    have hstB := symRun_reloc tSymWrB tIndepWrB tcWrB tA hpcA trivial
    set tB := tSymWrB.res.st.toState tA (tSymWrB.res.pc.eval tA + (0x2bdc#64 - 0x1000#64))
    have hregsB : RegsPreserved [.x5, .x8] tA tB := SymState.regsPreserved tPresWrB tA _
    have hmemB : ∀ a, tB.getMem a = tA.getMem a := SymState.memEq_of_nil tMemNilWrB tA _
    have hrB : RegsPreserved hwClob t tB := hrA.trans hregsB (fun _ h => h) (by decide)
    have hmB : ∀ a, tB.getMem a = t.getMem a := fun a => (hmemB a).trans (hmA a)
    have hremB : rv64_remu (BitVec.ofNat 64 (r + j * htWireRadix l)) 0x44000#64 + 1#64 =
        BitVec.ofNat 64 (r + 1) := by
      rw [hReq, remu_res r j (by rwa [← hReq]) (by rwa [← hKeq]),
        show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have htB_8 : tB.getReg .x8 = BitVec.ofNat 64 (r + 1) := by
      simp only [tB, SymState.toState_getReg, tSymWrB.res, RegFile.get, E.eval, BinOp.eval, htA_8]; exact hremB
    have hgeuB : (!(BitVec.ult (BitVec.ofNat 64 (r + 1)) 0x44000#64)) = decide (¬ (r + 1 < htWireRadix l)) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by rw [hReq] at hr; omega), hReq]
      by_cases h : r + 1 < 278528 <;> simp [h]
    constructor
    · intro hr'
      have hpcB : tB.pc = 0x2bec#64 := by
        simp only [tB, SymState.toState_pc, tSymWrB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, hremB, hgeuB,
          hr', not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hstL := symRun_reloc tSymLoopJ tIndepLoopJ tcLoopJ tB hpcB trivial
      set tL := tSymLoopJ.res.st.toState tB (tSymLoopJ.res.pc.eval tB + (0x2bec#64 - 0x1000#64))
      exact ⟨tL, ((hstJ0.trans hstA).trans hstB).trans hstL,
        by simp only [tL, SymState.toState_pc, tSymLoopJ.res, E.eval]; decide,
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x8 (by simp), htB_8],
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x21 (by simp), hregsB .x21 (by decide), htA_21],
        hrB.trans (SymState.regsPreserved tPresLoopJ tB _) (fun _ h => h) (by simp),
        fun a => (SymState.memEq_of_nil tMemNilLoopJ tB _ a).trans (hmB a)⟩
    · intro hr'
      have hpcB : tB.pc = 0x2bf0#64 := by
        simp only [tB, SymState.toState_pc, tSymWrB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, hremB, hgeuB,
          hr', not_false_eq_true, decide_true, ↓reduceIte]; decide
      have hstF := symRun_reloc tSymFailJ tIndepFailJ tcFailJ tB hpcB trivial
      set tF := tSymFailJ.res.st.toState tB (tSymFailJ.res.pc.eval tB + (0x2bf0#64 - 0x1000#64))
      exact ⟨tF, ((hstJ0.trans hstA).trans hstB).trans hstF,
        by simp only [tF, SymState.toState_pc, tSymFailJ.res, E.eval]; decide,
        hrB.trans (SymState.regsPreserved tPresFailJ tB _) (fun _ h => h) (by simp),
        fun a => (SymState.memEq_of_nil tMemNilFailJ tB _ a).trans (hmB a)⟩

theorem hwSearch (sk : SecretKey) (msg : Message) (l tree leaf targetCarry : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (htc : targetCarry < htCarryT l) :
    ∀ (fuel r j : Nat) (s : MachineState), 1 ≤ fuel → fuel ≤ htMaxCtr l →
      r < htWireRadix l → j < HT_CANDS →
      s.pc = 0x1424#64 → SignStatic cache sk msg s → s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) → s.getReg .x9 = hwBase l leaf cur →
      s.getReg .x21 = BitVec.ofNat 64 fuel → s.getReg .x22 = BitVec.ofNat 64 targetCarry →
      HbufTail s tree cur →
      SimRun signImage s (resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
          (decodeHWotsCarry l) targetCarry (htWireRadix l) HT_CANDS fuel r j)
        (HW_ITER_STEPS * fuel)
        (fun t res c =>
          c.steps ≤ HW_ITER_STEPS * fuel ∧
          c.cycles ≤ HW_ITER_CYCLES * fuel ∧
          RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
          match res with
          | none => t.pc = 0x28a4#64
          | some (ctrL, v) => ctrL < HT_RES_SPACE ∧ t.pc = 0x1468#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
              ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) := by
  have hReq : htWireRadix l = 278528 := rfl
  have hKeq : HT_CANDS = 7 := rfl
  obtain ⟨hsJN, hcJN, hsNA, hcNA, hsNB, hcNB, hsNC, hcNC, hsNF, hcNF,
    hsLJ, hcLJ, hsFJ, hcFJ, hsJW, hcJW, hsWA, hcWA, hsWB, hcWB⟩ := hwSymCounts
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h1; omega
  | succ fuel' ih =>
    intro r j s _ hfle hr hj hpc hstat hx3 hx8 hx9 hx21 hx22 htail
    have hctrLt : r + j * htWireRadix l < HT_RES_SPACE := by
      unfold HT_RES_SPACE; rw [hReq] at hr ⊢; rw [hKeq] at hj; omega
    have hT := hwTrial sk msg l tree leaf (r + j * htWireRadix l) targetCarry cur hl hlf
      (lt_trans hctrLt (by unfold HT_RES_SPACE HT_CANDS; norm_num)) htc s hpc hstat hx3 hx8 hx9 hx22 htail
    unfold resSearch; simp only [hr, ↓reduceIte]
    refine (SimRun.bind hT (m₂ := 12 + HW_ITER_STEPS * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 12 + HW_ITER_STEPS * fuel' ∧
        c.cycles ≤ 11 + HW_ITER_CYCLES * fuel' ∧
        RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
        match res with
        | none => t.pc = 0x28a4#64
        | some (ctrL, v) => ctrL < HT_RES_SPACE ∧ t.pc = 0x1468#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
            ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i)
      (fun t ans c₁ hP _ => ?_)).conseq (m₂ := HW_ITER_STEPS * (fuel' + 1)) (by rw [Nat.mul_succ]; unfold HW_ITER_STEPS; omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hmatch⟩ := hP
      have htx8 : t.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := by rw [hregsT .x8 (by decide), hx8]
      have htx21 : t.getReg .x21 = BitVec.ofNat 64 (fuel' + 1) := by rw [hregsT .x21 (by decide), hx21]
      have hregsT' : RegsPreserved hwClob s t := hregsT.mono (by decide)
      cases hcar : decodeHWotsCarry l ans with
      | none =>
        rw [hcar] at hmatch
        obtain ⟨hN0, hNs⟩ := hwStepNone l fuel' r j hr hj hfle t hmatch htx8 htx21
        cases fuel' with
        | zero =>
          obtain ⟨tF, hstF, hpcF, hrF, hmF⟩ := hN0 rfl
          have hres0 : (if j + 1 < HT_CANDS then resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
              (decodeHWotsCarry l) targetCarry (htWireRadix l) HT_CANDS 0 r (j + 1)
              else resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
              (decodeHWotsCarry l) targetCarry (htWireRadix l) HT_CANDS 0 (r + 1) 0) = pure none := by
            split_ifs <;> rfl
          rw [hres0]
          refine (SimRun.of_steps_val none hstF).conseq (m₂ := 12 + HW_ITER_STEPS * 0) (by omega) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨by dsimp only; omega, by dsimp only; omega, hregsT'.trans hrF (fun _ h => h) (fun _ h => h),
            fun a ha => (hmF a).trans (hmemT a ha), hpcF⟩
        | succ f'' =>
          obtain ⟨hNj, hNnj⟩ := hNs f'' rfl
          by_cases hj' : j + 1 < HT_CANDS
          · rw [if_pos hj']
            obtain ⟨tL, hstL, hpcL, hx8L, hx21L, hrL, hmL⟩ := hNj hj'
            have hrSL : RegsPreserved hwClob s tL := hregsT'.trans hrL (fun _ h => h) (fun _ h => h)
            have hmSL : MemEqOutside hwMem s tL := fun a ha => (hmL a).trans (hmemT a ha)
            have hrec := ih r (j + 1) tL (by omega) (by omega) hr hj' hpcL
              (hstat.of_memEqOutside (hrSL .x2 (by decide)) hmSL staticFree_hwMem)
              (by rw [hrSL .x3 (by decide), hx3]) hx8L (by rw [hrSL .x9 (by decide), hx9])
              hx21L (by rw [hrSL .x22 (by decide), hx22]) (htail.of_memEq hmSL)
            refine (SimRun.steps_then hstL hrec).conseq (m₂ := 12 + HW_ITER_STEPS * (f'' + 1)) (by omega) ?_
            rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
            exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
              hrSL.trans hregs' (fun _ h => h) (fun _ h => h), hmSL.trans hmem', hm'⟩
          · rw [if_neg hj']
            obtain ⟨hNr, hNnr⟩ := hNnj hj'
            by_cases hr' : r + 1 < htWireRadix l
            · obtain ⟨tL, hstL, hpcL, hx8L, hx21L, hrL, hmL⟩ := hNr hr'
              have hrSL : RegsPreserved hwClob s tL := hregsT'.trans hrL (fun _ h => h) (fun _ h => h)
              have hmSL : MemEqOutside hwMem s tL := fun a ha => (hmL a).trans (hmemT a ha)
              have hrec := ih (r + 1) 0 tL (by omega) (by omega) hr' (by decide) hpcL
                (hstat.of_memEqOutside (hrSL .x2 (by decide)) hmSL staticFree_hwMem)
                (by rw [hrSL .x3 (by decide), hx3]) (by rw [hx8L, Nat.zero_mul, Nat.add_zero])
                (by rw [hrSL .x9 (by decide), hx9]) hx21L (by rw [hrSL .x22 (by decide), hx22])
                (htail.of_memEq hmSL)
              refine (SimRun.steps_then hstL hrec).conseq (m₂ := 12 + HW_ITER_STEPS * (f'' + 1)) (by omega) ?_
              rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
              exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
                hrSL.trans hregs' (fun _ h => h) (fun _ h => h), hmSL.trans hmem', hm'⟩
            · obtain ⟨tF, hstF, hpcF, hrF, hmF⟩ := hNnr hr'
              unfold resSearch; simp only [hr', ↓reduceIte]
              refine (SimRun.of_steps_val none hstF).conseq (m₂ := 12 + HW_ITER_STEPS * (f'' + 1)) (by omega) ?_
              rintro u res c ⟨rfl, rfl, rfl⟩ _
              exact ⟨by dsimp only; omega, by dsimp only; omega, hregsT'.trans hrF (fun _ h => h) (fun _ h => h),
                fun a ha => (hmF a).trans (hmemT a ha), hpcF⟩
      | some vc =>
        obtain ⟨v, c0⟩ := vc
        rw [hcar] at hmatch; dsimp only at hmatch ⊢
        by_cases hceq : c0 = targetCarry
        · rw [if_pos hceq] at hmatch ⊢
          obtain ⟨hpcT, hx11T, hdigT⟩ := hmatch
          refine (SimRun.of_steps_val (some (r + j * htWireRadix l, v)) (Steps.refl t)).conseq (by omega) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨by simp, by simp, hregsT', hmemT, hctrLt, hpcT, htx8, hx11T, decodeHWotsCarry_valid hcar, hdigT⟩
        · rw [if_neg hceq] at hmatch ⊢
          obtain ⟨hW0, hWs⟩ := hwStepWrong l fuel' r j hr hj hfle t hmatch htx8 htx21
          cases fuel' with
          | zero =>
            obtain ⟨tF, hstF, hpcF, hrF, hmF⟩ := hW0 rfl
            refine (SimRun.of_steps_val none hstF).conseq (m₂ := 12 + HW_ITER_STEPS * 0) (by omega) ?_
            rintro u res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨by dsimp only; omega, by dsimp only; omega, hregsT'.trans hrF (fun _ h => h) (fun _ h => h),
              fun a ha => (hmF a).trans (hmemT a ha), hpcF⟩
          | succ f'' =>
            obtain ⟨hWr, hWnr⟩ := hWs f'' rfl
            by_cases hr' : r + 1 < htWireRadix l
            · obtain ⟨tL, hstL, hpcL, hx8L, hx21L, hrL, hmL⟩ := hWr hr'
              have hrSL : RegsPreserved hwClob s tL := hregsT'.trans hrL (fun _ h => h) (fun _ h => h)
              have hmSL : MemEqOutside hwMem s tL := fun a ha => (hmL a).trans (hmemT a ha)
              have hrec := ih (r + 1) 0 tL (by omega) (by omega) hr' (by decide) hpcL
                (hstat.of_memEqOutside (hrSL .x2 (by decide)) hmSL staticFree_hwMem)
                (by rw [hrSL .x3 (by decide), hx3]) (by rw [hx8L, Nat.zero_mul, Nat.add_zero])
                (by rw [hrSL .x9 (by decide), hx9]) hx21L (by rw [hrSL .x22 (by decide), hx22])
                (htail.of_memEq hmSL)
              refine (SimRun.steps_then hstL hrec).conseq (m₂ := 12 + HW_ITER_STEPS * (f'' + 1)) (by omega) ?_
              rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
              exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
                hrSL.trans hregs' (fun _ h => h) (fun _ h => h), hmSL.trans hmem', hm'⟩
            · obtain ⟨tF, hstF, hpcF, hrF, hmF⟩ := hWnr hr'
              unfold resSearch; simp only [hr', ↓reduceIte]
              refine (SimRun.of_steps_val none hstF).conseq (m₂ := 12 + HW_ITER_STEPS * (f'' + 1)) (by omega) ?_
              rintro u res c ⟨rfl, rfl, rfl⟩ _
              exact ⟨by dsimp only; omega, by dsimp only; omega, hregsT'.trans hrF (fun _ h => h) (fun _ h => h),
                fun a ha => (hmF a).trans (hmemT a ha), hpcF⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hs1, hc1, _⟩, _, ⟨hs2, hc2, hregs, hmem, hm⟩, _, rfl⟩ _
      refine ⟨by simp only [ExecCost.add] at *; rw [Nat.mul_succ]; unfold HW_ITER_STEPS at *; omega,
        by simp only [ExecCost.add] at *; rw [Nat.mul_succ]; unfold HW_ITER_CYCLES at *; omega, hregs, hmem, hm⟩

/-! ### 6. Prefix (`sign_ht_loop` + `ht_build_one_leaf`), `sign_hwots_ok`, loop tail -/

/-- Footprint of `ht_build_one_leaf` + `tSymPre2`. -/
def preMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (SEL_LO - 32, SEL_LO)]

def preClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x26, .x27, .x28, .x29, .x30, .x31]

theorem staticFree_preMem : ∀ r ∈ preMem, StaticFree r := by
  intro r hr
  simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)

theorem htPre (sk : SecretKey) (msg : Message) (l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hrp : remPos < 2 ^ 37) (s : MachineState) (hpc : s.pc = 0x135c#64) (hstat : SignStatic cache sk msg s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : Machine.BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (sibLeafM (skSeedOf sk) l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1)) 55050
      (fun u sibAns c =>
        c.steps ≤ 55050 ∧ c.cycles ≤ 320053 ∧ u.pc = 0x1424#64 ∧
        RegsPreserved preClob s u ∧ MemEqOutside preMem s u ∧
        u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
        u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
        u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
        u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
        u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
        u.getReg .x22 = BitVec.ofNat 64 (auth0Carry l (merkleNodeOf sibAns.1)) ∧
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
  set s1 := tSymPre1.res.st.toState s (tSymPre1.res.pc.eval s + (0x135c#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x139c#64 := by simp only [s1, SymState.toState_pc, tSymPre1.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x9, .x18, .x19, .x20, .x21, .x22, .x26, .x27] s s1 :=
    SymState.regsPreserved tPresPre1 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilPre1 s _
  have hleaf_lt : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  have hsib_lt : (remPos % 2 ^ htHeight l) ^^^ 1 < 4096 :=
    Nat.xor_lt_two_pow (by omega : remPos % 2 ^ htHeight l < 2 ^ 12) (by decide : 1 < 2 ^ 12)
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 l := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, hx3]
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
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 ((remPos % 2 ^ htHeight l) ^^^ 1) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    rw [bv_mask_mod remPos (htHeight l) (by omega) hh, bv_xor_one_ofNat _ (by omega)]
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 (htL l) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mL]
  have hs1_27 : s1.getReg .x27 = BitVec.ofNat 64 (htW l - 1) := by
    simp only [s1, SymState.toState_getReg, tSymPre1.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mW]
    exact BgsOwnerBase.bv_ofNat_sub1_small hW.1 hW.2
  -- `call ht_build_one_leaf`
  have hj2 : Steps signImage s1 1 1 ((s1.setReg .x1 0x13a0#64).setPC Machine.AutoLayout.SG_PC_ht_build_one_leaf) :=
    Steps.of_jal_ra_code tcChbol 0 _ _ rfl rfl _ _ rfl (by decide) s1 (by rw [hpc1]; rfl)
  set s2 := (s1.setReg .x1 0x13a0#64).setPC Machine.AutoLayout.SG_PC_ht_build_one_leaf
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hs2r : ∀ rg, rg ≠ .x1 → s2.getReg rg = s1.getReg rg := fun rg h => by
    simp only [s2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  have hsp2 : s2.getReg .x2 = SEL_BASE := by rw [hs2r .x2 (by decide), hregs1 .x2 (by decide), hstat.sp]
  have hbol := htBuildOneLeaf_spec (skSeedOf sk) l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1)
    SEL_BASE hl hsib_lt (by decide) (by decide) (by decide) s2 rfl hsp2
    ((hs2r .x9 (by decide)).trans hs1_9) ((hs2r .x18 (by decide)).trans hs1_18)
    ((hs2r .x22 (by decide)).trans hs1_22) ((hs2r .x26 (by decide)).trans hs1_26)
    ((hs2r .x27 (by decide)).trans hs1_27) ((hs2m _).trans hstat.seed.1) ((hs2m _).trans hstat.seed.2)
  have hpre := SimRun.steps_then (hst1.trans hj2) hbol
  refine (SignHMsg.SimRun.then_steps_var (M := 33) hpre ?_).conseq
    (by simp only [tSymPre1.res]; omega) (fun _ _ _ h _ => h)
  rintro s3 sibAns c ⟨c', ⟨hpc3, _, h15, _, hregs3, hmem3, hst3, hcy3⟩, _, rfl⟩ _
  have hpc3' : s3.pc = 0x13a0#64 := by
    rw [hpc3]; simp only [s2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have r12 : RegsPreserved [.x1, .x5, .x6, .x9, .x18, .x19, .x20, .x21, .x22, .x26, .x27] s s2 :=
    hregs1.trans ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
      (by decide) (by decide)
  have hmem_s3 : MemEqOutside preMem s s3 := fun a ha => by
    rw [hmem3 a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ha (0x1000, 0x11c0) (by simp [preMem])
      · exact ha (0x1200, 0x1220) (by simp [preMem])
      · exact ha (0x2800, 0x2980) (by simp [preMem])
      · exact ha (0x2a00, 0x2a10) (by simp [preMem])
      · rw [show SEL_BASE.toNat = SEL_LO from rfl]; exact ha (SEL_LO - 32, SEL_LO) (by simp [preMem])), hs2m]
  have hs3_x2 : s3.getReg .x2 = s.getReg .x2 := by rw [hregs3 .x2 (by decide), r12 .x2 (by decide)]
  have hstat3 : SignStatic cache sk msg s3 := hstat.of_memEqOutside hs3_x2 hmem_s3 staticFree_preMem
  have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs3 .x3 (by decide), r12 .x3 (by decide), hx3]
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) :=
    (hregs3 .x18 (by decide)).trans ((hs2r .x18 (by decide)).trans hs1_18)
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 (htHeight l) :=
    (hregs3 .x19 (by decide)).trans ((hs2r .x19 (by decide)).trans hs1_19)
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) :=
    (hregs3 .x20 (by decide)).trans ((hs2r .x20 (by decide)).trans hs1_20)
  have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) :=
    (hregs3 .x21 (by decide)).trans ((hs2r .x21 (by decide)).trans hs1_21)
  have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 (htL l) :=
    (hregs3 .x26 (by decide)).trans ((hs2r .x26 (by decide)).trans hs1_26)
  have hs3_27 : s3.getReg .x27 = BitVec.ofNat 64 (htW l - 1) :=
    (hregs3 .x27 (by decide)).trans ((hs2r .x27 (by decide)).trans hs1_27)
  have hch3 : Machine.BuildTree.ChildAt s3 cur.1 cur.2 := by
    have hk : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a80 → s3.getMem a = s.getMem a := fun a h1 h2 =>
      hmem_s3 a (fun r hr => by
        simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp only [SEL_LO]; omega))
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hch
    exact ⟨(hk _ (by decide) (by decide)).trans c0, (hk _ (by decide) (by decide)).trans c1,
      (hk _ (by decide) (by decide)).trans c2, (hk _ (by decide) (by decide)).trans c3,
      (hk _ (by decide) (by decide)).trans c4, (hk _ (by decide) (by decide)).trans c5⟩
  obtain ⟨_, _, _, _, _, _, mT, mRL⟩ := htp_mem s3 l hl hstat3.ht
  have hobl2 : tSymPre2.res.obligs s3 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymPre2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_x3]; decide)
  have hst4 := symRun_reloc tSymPre2 tIndepPre2 tcPre2 s3 hpc3' hobl2
  set u := tSymPre2.res.st.toState s3 (tSymPre2.res.pc.eval s3 + (0x13a0#64 - 0x1000#64))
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
  refine ⟨33, 36, u, le_rfl, Steps.of_eq hst4 rfl rfl,
    by simp only [ExecCost.add, tSymPre1.res]; omega,
    by simp only [ExecCost.add, tSymPre1.res]; omega,
    by simp only [u, SymState.toState_pc, tSymPre2.res, E.eval]; decide,
    ((r12.trans (c := preClob) hregs3 (by decide) (by decide)).trans hregs4 (fun _ h => h) (by decide)),
    fun a ha => by
      rw [hmem4 a (fun r hr => by
            simp at hr; subst hr
            rcases ha (0x1000, 0x11c0) (by simp [preMem]) with h | h <;> [left; right] <;> omega),
          hmem_s3 a ha],
    by simp [u, tSymPre2.res, RegFile.get, E.eval],
    ?_,
    (hregs4 .x18 (by decide)).trans hs3_18,
    (hregs4 .x19 (by decide)).trans hs3_19,
    (hregs4 .x20 (by decide)).trans hs3_20,
    (hregs4 .x21 (by decide)).trans hs3_21,
    ?_,
    (hregs4 .x26 (by decide)).trans hs3_26,
    (hregs4 .x27 (by decide)).trans hs3_27,
    ?_⟩
  · have hc16 : s3.getMem 10832#64 = BitVec.ofNat 64 (nodeHiBit cur.1) := hch3.2.2.1
    have hc48 : s3.getMem 10864#64 = BitVec.ofNat 64 (nodeHiBit cur.2) := hch3.2.2.2.2.2
    simp only [u, SymState.toState_getReg, tSymPre2.res, RegFile.get, E.eval, BinOp.eval, sh1, sh8, sh12, sh48]
    rw [hc16, hc48, hs3_x3, hs3_20]; rfl
  · simp only [u, SymState.toState_getReg, tSymPre2.res, RegFile.get, E.eval, BinOp.eval, hs3_x3, sh7, mT, mRL,
      h15, hrl_sh]
    exact carriedCarry_regs l (inMerkle_merkleNodeOf sibAns.1)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [u, SymState.toState_getMem, tSymPre2.res, memEval, Addr.eval, E.eval, ↓reduceIte, hs3_18]
    · rw [← hch3.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch3.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch3.2.2.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch3.2.2.2.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · simp [u, tSymPre2.res, memEval, Addr.eval, E.eval]
    · simp [u, tSymPre2.res, memEval, Addr.eval, E.eval]

/-- The `CTRS` cells written by `sign_hwots_ok` (`CTRS[1 + l]` and `CTRS[6]`). -/
def okMem (l : Nat) : List (Nat × Nat) := [(0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388)]

theorem ctrs48_ne (l : Nat) (hl : l < 4) : (4992#64 : Word) ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

theorem hwOk (sk : SecretKey) (msg : Message) (l ctr sI : Nat) (hl : l < 4) (hctr : ctr < HT_RES_SPACE)
    (s : MachineState) (hpc : s.pc = 0x1468#64) (hstat : SignStatic cache sk msg s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 sI) :
    ∃ u, Steps signImage s 19 (15 + tSymStore.res.cycles) u ∧ u.pc = Dispatch.PC 0 ∧
      u.getReg .x1 = 0x14a4#64 ∧ u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
      u.getReg .x9 = BitVec.ofNat 64 l ∧ u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
      RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s u ∧ MemEqOutside (okMem l) s u ∧
      u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      u.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) := by
  have hobl1 : tSymOk1.res.obligs s := by
    simp only [Result.obligs, tSymOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst1 := symRun_reloc tSymOk1 tIndepOk1 tcOk1 s hpc hobl1
  set s1a := tSymOk1.res.st.toState s (tSymOk1.res.pc.eval s + (0x1468#64 - 0x1000#64))
  have hpc1a : s1a.pc = 0x1480#64 := by simp only [s1a, SymState.toState_pc, tSymOk1.res, E.eval]; decide
  have hregs1a : RegsPreserved [.x5, .x6] s s1a := SymState.regsPreserved tPresOk1 s _
  have haddr : ((s.getReg .x3 + 1#64) <<< 3 + 4944#64) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    rw [hx3]; exact ctrs_addr l hl
  have hs1a_x5 : s1a.getReg .x5 = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    simp only [s1a, SymState.toState_getReg, tSymOk1.res, RegFile.get, E.eval, BinOp.eval, sh3]
    exact haddr
  have hs1a_x8 : s1a.getReg .x8 = BitVec.ofNat 64 ctr := (hregs1a .x8 (by decide)).trans hx8
  have hstJ := symRun_reloc tSymOkJ tIndepOkJ tcOkJ s1a hpc1a trivial
  set s1b := tSymOkJ.res.st.toState s1a (tSymOkJ.res.pc.eval s1a + (0x1480#64 - 0x1000#64))
  have hpc1b : s1b.pc = 0x2bf4#64 := by simp only [s1b, SymState.toState_pc, tSymOkJ.res, E.eval]; decide
  have hregs1b : RegsPreserved [] s1a s1b := SymState.regsPreserved tPresOkJ s1a _
  have hmem1b : ∀ a, s1b.getMem a = s1a.getMem a := SymState.memEq_of_nil tMemNilOkJ s1a _
  have hs1b_x5 : s1b.getReg .x5 = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := (hregs1b .x5 (by simp)).trans hs1a_x5
  have hs1b_x8 : s1b.getReg .x8 = BitVec.ofNat 64 ctr := (hregs1b .x8 (by simp)).trans hs1a_x8
  have hoblS : tSymStore.res.obligs s1b := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1b_x5]; decide)
  have hstS := symRun_reloc tSymStore tIndepStore tcStore s1b hpc1b hoblS
  set s1 := tSymStore.res.st.toState s1b (tSymStore.res.pc.eval s1b + (0x2bf4#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1484#64 := by simp only [s1, SymState.toState_pc, tSymStore.res, E.eval]; decide
  have hregsS : RegsPreserved [.x6, .x8] s1b s1 := SymState.regsPreserved tPresStore s1b _
  have hregs1ab : RegsPreserved [.x5, .x6] s s1b := hregs1a.trans hregs1b (fun _ h => h) (by simp)
  have hregs1 : RegsPreserved [.x5, .x6, .x8] s s1 := hregs1ab.trans hregsS (by decide) (by decide)
  have hremC : rv64_remu (BitVec.ofNat 64 ctr) 0x44000#64 = BitVec.ofNat 64 (ctr % htWireRadix l) := by
    rw [show (0x44000#64 : Word) = BitVec.ofNat 64 278528 from rfl, rv64_remu]
    split_ifs with hz
    · exfalso; exact absurd hz (by decide)
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt (lt_trans hctr (by unfold HT_RES_SPACE HT_CANDS; norm_num)),
        bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by unfold htWireRadix; omega)]; rfl
  have hmA : s1.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) := by
    simp only [s1, SymState.toState_getMem, tSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1b_x5, hs1b_x8,
      BitVec.add_zero, ↓reduceIte]
    exact hremC
  have hmB : s1.getMem 4992#64 = BitVec.ofNat 64 sI := by
    simp only [s1, SymState.toState_getMem, tSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1b_x5,
      BitVec.add_zero, ctrs48_ne l hl, ↓reduceIte, hmem1b]
    simp only [s1a, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, ↓reduceIte, hx11]
  have hmem1 : MemEqOutside (okMem l) s s1 := by
    intro a ha
    have h0 := ha (0x1358 + 8 * l, 0x1360 + 8 * l) (by simp [okMem])
    have h1 := ha (0x1380, 0x1388) (by simp [okMem])
    have hne1 : a ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
      intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    have hne2 : a ≠ 4992#64 := by intro heq; rw [heq] at h1; simp at h1
    simp only [s1, SymState.toState_getMem, tSymStore.res, memEval, Addr.eval, E.eval, hs1b_x5, BitVec.add_zero, hne1, ↓reduceIte,
      hmem1b]
    simp only [s1a, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, hne2, ↓reduceIte]
  have hsf : ∀ r ∈ okMem l, StaticFree r := by
    intro r hr
    simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)
  have hstat1 : SignStatic cache sk msg s1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1 hsf
  have hx3' : s1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  obtain ⟨_, _, _, _, mOB, mAB, _, _⟩ := htp_mem s1 l hl hstat1.ht
  have hobl2 : tSymOk2.res.obligs s1 := by
    simp only [Result.obligs, tSymOk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3', sh7]
    exact ⟨htp_valid l 104 hl (by omega) (by omega), htp_valid l 72 hl (by omega) (by omega)⟩
  have hst2 := symRun_reloc tSymOk2 tIndepOk2 tcOk2 s1 hpc1 hobl2
  set s2 := tSymOk2.res.st.toState s1 (tSymOk2.res.pc.eval s1 + (0x1484#64 - 0x1000#64))
  have hpc2 : s2.pc = 0x14a0#64 := by simp only [s2, SymState.toState_pc, tSymOk2.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s1 s2 := SymState.regsPreserved tPresOk2 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilOk2 s1 _
  have hj : Steps signImage s2 1 1 ((s2.setReg .x1 0x14a4#64).setPC (Dispatch.PC 0)) :=
    Steps.of_jal_ra_code tcCbt 0 _ _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2]; rfl)
  set u := (s2.setReg .x1 0x14a4#64).setPC (Dispatch.PC 0)
  have hum : ∀ a, u.getMem a = s2.getMem a := fun a => by
    simp only [u, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hur : ∀ rg, rg ≠ .x1 → u.getReg rg = s2.getReg rg := fun rg h => by
    simp only [u, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  refine ⟨u, Steps.of_eq (((hst1.trans hstJ).trans hstS).trans (hst2.trans hj))
    (by simp [tSymOk1.res, tSymOkJ.res, tSymStore.res, tSymOk2.res])
    (by simp [tSymOk1.res, tSymOkJ.res, tSymStore.res, tSymOk2.res]), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- Loop tail (`rel 297..300`): `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`. -/
theorem htTail (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = 0x14a4#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if l + 1 < 4 then 0x135c#64 else 0x14b4#64) ∧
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
def layerMem (l : Nat) : List (Nat × Nat) := hwMem ++ (0x1008, 0x1040) :: okMem l ++ treeMem l

theorem treeMem_gap (l a : Nat) (h1 : 0x1220 ≤ a) (h2 : a < 0x1600) :
    ∀ r ∈ treeMem l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  simp only [treeMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SEL_LO]; omega)

theorem hbtFrame_memEq {l leaf sI : Nat} (hl : l < 4) (hsI : sI < htL l) {u t : MachineState}
    (hsp : u.getReg .x2 = SEL_BASE)
    (h : Machine.BuildTree.HbtMemFrame (u.getReg .x2) (Machine.BuildTree.hbtWritten (some leaf) l (13 + htOthBase l)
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
    simp only [Machine.BuildTree.htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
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

theorem narrAtSign_of_eq {s t : MachineState} {j : Nat} {nd : Node} (hm : ∀ a, t.getMem a = s.getMem a)
    (h : Machine.SigCodec.NarrAtSign s j nd) : Machine.SigCodec.NarrAtSign t j nd := by
  unfold Machine.SigCodec.NarrAtSign at h ⊢
  cases hnc : Machine.SigCodec.narrCarryLayer j with
  | none => rw [hnc] at h; exact narrAt_of_eq hm h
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
  rcases hr with rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)

theorem digits_toNat (i : Nat) (hi : i < 24) : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
  simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 8. The layer tree call -/

/-- The top layer reads the prebuilt cache instead of rebuilding its tree. -/
def layerTreeCycles (l : Nat) : Nat :=
  if l = 3 then 314230 else Machine.BuildTree.htBuildTreeMaxCycles (htHeight l)

/-- Postcondition of the layer's `ht_build_tree` call. -/
def TreePost (extra l _leaf sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node)
    (c : ExecCost) : Prop :=
  t.pc = 0x14a4#64 ∧ (l < 3 → Machine.BuildTree.ChildAt t r.1.1 r.1.2) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  (∀ ci < htL l, NarrAt t (chainIdxNat l (13 + htOthBase l) sI ci) (r.2.2.getD ci 0)) ∧
  (∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (r.2.1.getD h 0) ∧ InMerkle (r.2.1.getD h 0)) ∧
  RegsPreserved Machine.BuildTree.htBuildTreeClob u t ∧ MemEqOutside (treeMem l) u t ∧
  c.steps ≤ Machine.BuildTree.htBuildTreeMaxSteps (htHeight l) + extra ∧ c.cycles ≤ layerTreeCycles l + extra

theorem htTreeBody (sk : SecretKey) (msg : Message) (l tree leaf sI : Nat) (v : WotsDigits)
    (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hTop : l = 3 → tree = 0) (hv : wotsValid l v) (u : MachineState) (hpc : u.pc = Dispatch.target l)
    (hstat : SignStatic cache sk msg u) (hx1 : u.getReg .x1 = 0x14a4#64)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (CarryScheme.layerSignM cache (skSeedOf sk) l tree leaf (htVf v)) (Machine.BuildTree.htBuildTreeMaxSteps (htHeight l))
      (fun t r c => TreePost 0 l leaf sI u t r c) := by
  obtain ⟨hh1, hh2, _, _, _, _, hob, hab, habN, _⟩ := ht_cfg l hl
  have hsp := hstat.sp
  have hsI' : sI < htL l := hsI ▸ step1Idx_lt l v
  have hN : u.getMem (Machine.BuildTree.htNAddr l) = BitVec.ofNat 64 (htN l) := by
    have h := hstat.ht l hl
    simp only at h
    rw [← Machine.BuildTree.htNAddr_eq_table l hl]; exact h.2.2.2.2.2.2.2.2.2.2.1
  have hsp_al : (u.getReg .x2).toNat % 8 = 0 := by rw [hsp]; decide
  have hsp_lo : 0x6000 ≤ (u.getReg .x2).toNat - 48 := by rw [hsp]; decide
  have hsp_hi : (u.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [hsp]; decide
  have hvf : ∀ ci < htL l, htVf v ci ≤ htW l - 1 ∧
      (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci :=
    fun ci hci => ⟨htVf_le hv ci hci, by rw [hdig ci hci]; rfl⟩
  have hpc' : ∀ t : MachineState, t.pc = u.getReg .x1 &&& ~~~1#64 → t.pc = 0x14a4#64 := fun t ht => by
    rw [ht, hx1]; decide
  unfold CarryScheme.layerSignM
  by_cases hm : l < 3
  · rw [if_neg (by omega)]
    have hpcOld : u.pc = Machine.AutoLayout.SG_PC_ht_build_tree := by simpa [Dispatch.target, show l ≠ 3 by omega] using hpc
    have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    unfold htLayerSignM
    rw [if_pos hmg, Machine.BuildTree.treeTopM_eq_treeTopHM]
    refine (Machine.BuildTree.htBuildTreeMerged_spec CarryMachine.Layouts.htBuildTreeLayout_sign (skSeedOf sk) l tree (htHeight l)
      (13 + htOthBase l) (141 + htAuthBase l) sI (some leaf) (some (htVf v)) hl (by omega) hh1 hh2
      (fun tl htl => by cases htl; exact hleaf) (fun tl htl => by cases htl; exact hpres) u hpcOld hsp_al hsp_lo
      hsp_hi hx8 hx9 hx18 hx19 hx20 hx21 hx26 hx27 hstat.seed.1 hstat.seed.2 hN
      (fun tl htl => ⟨hsI', hob, hab, habN, hctr, htVf v, rfl, hvf⟩)).conseq le_rfl ?_
    rintro t r c ⟨⟨hpcT, hch, _, hregs, hframe, htgt⟩, hcs, hcc⟩ _
    obtain ⟨hl1, hl2, hn1, hn2⟩ := htgt leaf rfl
    refine ⟨hpc' t hpcT, fun _ => hch, hl1, hl2, hn1, hn2, hregs, hbtFrame_memEq hl hsI' hsp hframe, hcs, ?_⟩
    simpa [layerTreeCycles, show l ≠ 3 by omega] using hcc
  · have hl3 : l = 3 := by omega
    subst l
    have ht0 := hTop rfl
    subst tree
    have hf : leaf < 416 := hpres
    rw [if_pos ⟨rfl,rfl,by omega⟩]
    have hcm : ∀ h < 9, InMerkle ((TopCache.auth cache leaf).getD h 0) := by
      intro h hh
      simp only [TopCache.auth,TopCache.authAt,List.getD,List.getElem?_map,List.getElem?_range hh,
        Option.map_some,Option.getD_some]
      exact (hstat.cached _ (Machine.CarryCachedLayer.sibling_key leaf h (by omega) hh)).2.2.2
    have hin : Machine.CarryCachedLayer.CallInput u (skSeedOf sk) leaf
        (13+htOthBase 3) (141+htAuthBase 3) sI (htVf v) :=
      ⟨by change u.pc = 0x3904#64; simpa [Dispatch.target] using hpc,hsp,hx8,hx9,hx18,hx19,hx20,hx21,hx26,hx27,
        hstat.seed.1,hstat.seed.2,hN,hctr,fun i hi => (hvf i hi).2⟩
    have hc := Machine.CarryCachedLayer.cached_layer_call CarryMachine.Layouts.cachedLayer
      (skSeedOf sk) leaf (13+htOthBase 3) (141+htAuthBase 3) sI (htVf v) cache hf
      (by decide) hsI' (by decide) (by decide) (fun i hi => (hvf i hi).1) hcm u hin hstat.cached
    apply hc.conseq (by decide)
    rintro t r c ⟨⟨hpcT,_,hregs,hframe,hl1,hl2,hn1,hn2⟩,_,_,hcs,hcc⟩ _
    exact ⟨hpc' _ hpcT,fun h => by omega,hl1,hl2,hn1,hn2,hregs,
      hbtFrame_memEq (by decide) hsI' hsp hframe,by exact le_trans hcs (by decide),by exact le_trans hcc (by decide)⟩

theorem htTree (sk : SecretKey) (msg : Message) (l tree leaf sI : Nat) (v : WotsDigits)
    (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hTop : l = 3 → tree = 0) (hv : wotsValid l v) (u : MachineState) (hpc : u.pc = Dispatch.PC 0)
    (hstat : SignStatic cache sk msg u) (hx1 : u.getReg .x1 = 0x14a4#64)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (CarryScheme.layerSignM cache (skSeedOf sk) l tree leaf (htVf v)) (Machine.BuildTree.htBuildTreeMaxSteps (htHeight l)+3)
      (fun t r c => TreePost 3 l leaf sI u t r c) := by
  obtain ⟨d,hd,hpd,hrd,hmd⟩ := Dispatch.dispatch l hl u hpc hx9
  have hdstat : SignStatic cache sk msg d := hstat.of_memEqOutside (ranges := [])
    (hrd .x2 (by decide)) (fun a _ => hmd a) (by simp)
  have hh := htTreeBody sk msg l tree leaf sI v hl hleaf hpres hsI hTop hv d hpd hdstat
    ((hrd .x1 (by decide)).trans hx1) ((hrd .x8 (by decide)).trans hx8)
    ((hrd .x9 (by decide)).trans hx9) ((hrd .x18 (by decide)).trans hx18)
    ((hrd .x19 (by decide)).trans hx19) ((hrd .x20 (by decide)).trans hx20)
    ((hrd .x21 (by decide)).trans hx21) ((hrd .x26 (by decide)).trans hx26)
    ((hrd .x27 (by decide)).trans hx27) ((hmd _).trans hctr)
    (fun i hi => by rw [getByte_of_getMem (hmd _)]; exact hdig i hi)
  apply (SimRun.steps_then hd hh).conseq (by omega)
  rintro t r c ⟨c',⟨hp,hch,hl1,hl2,hn1,hn2,hr,hm,hs,hc⟩,_,rfl⟩ _
  exact ⟨hp,hch,hl1,hl2,hn1,hn2,hrd.trans hr (by decide) (fun _ h => h),
    fun a ha => (hm a ha).trans (hmd a),by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

/-! ### 9. One layer -/

def LAYER_STEPS (l : Nat) : Nat :=
  55076 + HW_ITER_STEPS * htMaxCtr l + Machine.BuildTree.htBuildTreeMaxSteps (htHeight l)
def LAYER_CYCLES (l : Nat) : Nat :=
  320303 + HW_ITER_CYCLES * htMaxCtr l +
    layerTreeCycles l

/-- Registers the HT phase may change (`sp`, `s7..s9` are kept). -/
def htClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x22, .x26, .x27, .x28, .x29, .x30, .x31]

/-- What an accepted layer leaves behind (state after the loop tail). -/
def LayerOk (l remPos ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (t : MachineState) : Prop :=
  t.pc = (if l + 1 < 4 then 0x135c#64 else 0x14b4#64) ∧ t.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧
  t.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧ (l + 1 < 4 → Machine.BuildTree.ChildAt t r.1.1 r.1.2) ∧
  ctr < HT_RES_SPACE ∧ t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  NarrAt t (8 + l) (r.2.2.getD (step1Idx l v) 0) ∧
  (∀ j < htL l - 1, NarrAt t (13 + htOthBase l + j) ((removeAt (step1Idx l v) r.2.2).getD j 0)) ∧
  (∀ h < htHeight l, Machine.SigCodec.NarrAtSign t (141 + htAuthBase l + h) ((htAuthStrip l r.2.1).getD h 0))

theorem memEq_layer {l : Nat} {r : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r s t)
    (hsub : ∀ x ∈ r, x ∈ layerMem l) : MemEqOutside (layerMem l) s t :=
  BgsOwnerBase.memEq_sub h fun x hx => ⟨x, hsub x hx, le_rfl, le_rfl⟩

theorem preMem_sub_layer (l : Nat) : ∀ x ∈ preMem, ∃ y ∈ layerMem l, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  intro x hx
  simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [layerMem, treeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [layerMem, treeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [layerMem, treeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a80), by simp [layerMem, treeMem], le_rfl, by decide⟩
  · exact ⟨(SEL_LO - 48, SEL_LO), by simp [layerMem, treeMem], by simp [SEL_LO], le_rfl⟩

theorem htLayer (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l) (s : MachineState)
    (hpc : s.pc = 0x135c#64) (hstat : SignStatic cache sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos) (hch : Machine.BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (htLayerM cache (skSeedOf sk) l remPos cur) (LAYER_STEPS l)
      (fun t o c => c.steps ≤ LAYER_STEPS l ∧ c.cycles ≤ LAYER_CYCLES l ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x28a4#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpow⟩ := ht_cfg l hl
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have hleaf : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  have hPre := htPre sk msg l remPos cur hl hrp37 s hpc hstat hx3 hx4 hch
  unfold htLayerM
  refine (SimRun.bind hPre
    (m₂ := HW_ITER_STEPS * htMaxCtr l + (26 + Machine.BuildTree.htBuildTreeMaxSteps (htHeight l)))
    (P₂ := fun _ _ _ (t : MachineState)
      (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
      c.steps ≤ HW_ITER_STEPS * htMaxCtr l + (26 + Machine.BuildTree.htBuildTreeMaxSteps (htHeight l)) ∧
      c.cycles ≤ HW_ITER_CYCLES * htMaxCtr l +
        (22 + tSymStore.res.cycles + layerTreeCycles l) ∧
      RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
      match o with
      | none => t.pc = 0x28a4#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun u1 sibAns c0 hP0 _ => ?_)).conseq (by unfold LAYER_STEPS; omega) ?_
  · obtain ⟨_, _, hpc1, hregs1, hmem1, h1x8, h1x9, h1x18, h1x19, h1x20, h1x21, h1x22, h1x26, h1x27, htail1⟩ := hP0
    have hstat1 : SignStatic cache sk msg u1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1 staticFree_preMem
    have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
    have h1x4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hregs1 .x4 (by decide)).trans hx4
    have hmem1L : MemEqOutside (layerMem l) s u1 := BgsOwnerBase.memEq_sub hmem1 (preMem_sub_layer l)
    have hS := hwSearch sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
      (auth0Carry l (merkleNodeOf sibAns.1)) cur hl (by omega) (auth0Carry_lt l _)
      (htMaxCtr l) 0 0 u1 (htMaxCtr_pos l) le_rfl (htWireRadix_pos l) (by decide)
      hpc1 hstat1 h1x3 (by simpa using h1x8) h1x9 h1x21 h1x22 htail1
    refine (SimRun.bind hS (m₂ := 26 + Machine.BuildTree.htBuildTreeMaxSteps (htHeight l))
      (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
        (c : ExecCost) =>
        c.steps ≤ 26 + Machine.BuildTree.htBuildTreeMaxSteps (htHeight l) ∧
        c.cycles ≤ 22 + tSymStore.res.cycles + layerTreeCycles l ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x28a4#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t)
      (fun t found c₁ hP _ => ?_)).conseq (by omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hmT⟩ := hP
      have hregs_sT : RegsPreserved htClob s t := hregs1.trans hregsT (by decide) (by decide)
      have hmem_sT : MemEqOutside (layerMem l) s t := hmem1L.trans (memEq_layer hmemT (by intro x hx; simp [layerMem, hx]))
      have htx3 : t.getReg .x3 = BitVec.ofNat 64 l := (hregsT .x3 (by decide)).trans h1x3
      have htx4 : t.getReg .x4 = BitVec.ofNat 64 remPos := (hregsT .x4 (by decide)).trans h1x4
      rcases found with _ | ⟨ctr, v⟩
      · refine (SimRun.of_steps_val none (Steps.refl t)).conseq (by omega) ?_
        rintro u o c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregs_sT, hmem_sT, hmT, htx3, htx4⟩
      · obtain ⟨hctr, hpcT, htx8, htx11, hv, hdig⟩ := hmT
        have hstatT : SignStatic cache sk msg t := hstat1.of_memEqOutside (hregsT .x2 (by decide)) hmemT staticFree_hwMem
        obtain ⟨u2, hst2, hpc2, hu2x1, hu2x8, hu2x9, hu2x21, hregs2, hmem2, hu2sI, hu2ctr⟩ :=
          hwOk sk msg l ctr (step1Idx l v) hl hctr t hpcT hstatT htx3 htx8 htx11
        have hstat2 : SignStatic cache sk msg u2 :=
          hstatT.of_memEqOutside (hregs2 .x2 (by decide)) hmem2 (staticFree_okMem l hl)
        have hk : ∀ r, r ∉ ([.x1, .x5, .x6, .x8, .x9, .x21] : List Reg) → r ∉ hwClob →
            u2.getReg r = u1.getReg r := fun r h2 h1 => (hregs2 r h2).trans (hregsT r h1)
        have hdig2 : ∀ i < htL l, (u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i := fun i hi => by
          rw [getByte_of_getMem (hmem2 _ (by
            intro r hr
            have hal : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat ≤ (ADDR_DIGITS + BitVec.ofNat 64 i).toNat := by
              simp only [alignToDword, BitVec.toNat_and]; exact Nat.and_le_left
            have hd := digits_toNat i (lt_of_lt_of_le hi (ht_cfg l hl).2.2.2.1)
            simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> (left; dsimp only; omega)))]
          exact hdig i hi
        have hT := htTree sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (step1Idx l v) v hl hleaf
          hpres rfl (by
            intro h3; subst l
            rw [hrp,Nat.div_div_eq_div_mul]
            apply Nat.div_eq_of_lt
            norm_num [htBitOffset,htHeight] at *
            unfold POS_LIMIT HT_INST at hpos
            omega) hv u2 hpc2 hstat2 hu2x1 hu2x8 hu2x9
          ((hk .x18 (by decide) (by decide)).trans h1x18) ((hk .x19 (by decide) (by decide)).trans h1x19)
          ((hk .x20 (by decide) (by decide)).trans h1x20) hu2x21
          ((hk .x26 (by decide) (by decide)).trans h1x26) ((hk .x27 (by decide) (by decide)).trans h1x27)
          hu2sI hdig2
        refine (SimRun.steps_then hst2 (SimRun.bind hT (m₂ := 4)
          (P₂ := fun t3 r _ (t4 : MachineState)
            (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
            c = ⟨4, 4, 0, 0⟩ ∧ o = some (ctr, v, r) ∧ LayerOk l remPos ctr v r t4 ∧
            RegsPreserved [.x3, .x4, .x5] t3 t4 ∧ (∀ a, t4.getMem a = t3.getMem a))
          (fun t3 r c3 hP3 _ => ?_))).conseq (by omega) ?_
        · obtain ⟨hpc3, hch3, hl1, hl2, hn1, hn2, hregs3, hmem3, _, _⟩ := hP3
          have hx3_3 : t3.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), htx3]
          obtain ⟨t4, hst4, hpc4, hx3_4, hx4_4, hregs4, hmem4⟩ := htTail l hl t3 hpc3 hx3_3
          refine (SimRun.of_steps_val (some (ctr, v, r)) hst4).conseq le_rfl ?_
          rintro t' o' c' ⟨rfl, rfl, rfl⟩ _
          have hsI := step1Idx_lt l v
          refine ⟨rfl, rfl, ⟨hpc4, hx3_4, ?_, fun h => Machine.BuildTree.ChildAt.of_eq (hch3 (by omega)) hmem4, hctr, ?_, hl1,
            hl2, ?_, ?_, fun h hh => narrAtSign_of_eq hmem4 (narrAtSign_htAuth hl hl1 hn2 h hh)⟩, hregs4, hmem4⟩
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
        · rintro t4 o c ⟨c', ⟨t3, r, c3, c4, ⟨_, _, _, _, _, _, hregs3, hmem3, hcs3, hcc3⟩, _,
            ⟨rfl, rfl, hok, hregs4, hmem4⟩, _, rfl⟩, _, rfl⟩ _
          refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, ?_, ?_, hok⟩
          · have r23 : RegsPreserved htClob t t3 := hregs2.trans hregs3 (by decide) (by decide)
            exact (hregs_sT.trans r23 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (by decide)
          · intro a ha
            rw [hmem4, memEq_layer hmem3 (by intro x hx; simp [layerMem, hx]) a ha,
              memEq_layer hmem2 (by intro x hx; simp [layerMem, hx]) a ha, hmem_sT a ha]
    · rintro t o c ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, rfl⟩ _
      refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hregs, hmem, hm⟩
  · rintro t o c ⟨t₀, sibAns, c₀, c₁, ⟨hcs0, hcc0, _⟩, _, ⟨hcs1, hcc1, hregs, hmem, hm⟩, _, rfl⟩ _
    refine ⟨by simp only [ExecCost.add]; unfold LAYER_STEPS; omega,
      by simp only [ExecCost.add, tSymStore.res] at hcc1 ⊢; unfold LAYER_CYCLES; omega, hregs, hmem, hm⟩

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
  rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SEL_LO]; omega)

theorem layerMem_ctrs (l j : Nat) (hl : l < 4) (hj : j < 4) (hjl : j ≠ l) :
    ∀ r ∈ layerMem l, 0x1350 + 8 * (1 + j) < r.1 ∨ r.2 ≤ 0x1350 + 8 * (1 + j) := by
  intro r hr
  simp only [layerMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SEL_LO]; omega)

/-- Loop invariant at `sign_ht_loop` (layer `l < 4`) or at `call pack_sig` (`l = 4`). -/
structure HtInv (cache : TopCache.Table) (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState) : Prop where
  pc : s.pc = if l < 4 then 0x135c#64 else 0x14b4#64
  st : SignStatic cache sk msg s
  gp : s.getReg .x3 = BitVec.ofNat 64 l
  tp : s.getReg .x4 = BitVec.ofNat 64 remPos
  rp : remPos = pos / 2 ^ htBitOffset l
  child : l < 4 → Machine.BuildTree.ChildAt s cur.1 cur.2
  len1 : s1s.length = l
  len2 : oths.length = htOthBase l - 48
  len3 : auths.length = htAuthBase l - 3
  len4 : ctrs.length = l
  n1 : ∀ j < l, NarrAt s (8 + j) (s1s.getD j 0)
  n2 : ∀ j < htOthBase l - 48, NarrAt s (61 + j) (oths.getD j 0)
  n3 : ∀ j < htAuthBase l - 3, Machine.SigCodec.NarrAtSign s (144 + j) (auths.getD j 0)
  c : ∀ j < l, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) =
      BitVec.ofNat 64 (ctrs.reverse.getD j 0 % htWireRadix j) ∧
    ctrs.reverse.getD j 0 < HT_RES_SPACE

theorem HtInv.step {sk : SecretKey} {msg : Message} {pos l remPos : Nat} {cur : Node × Node}
    {s1s oths auths : List Node} {ctrs : List Nat} {s t : MachineState} (hl : l < 4) (ctr : Nat)
    (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (hinv : HtInv cache sk msg pos l remPos cur s1s oths auths ctrs s) (hstat : SignStatic cache sk msg t)
    (hmem : MemEqOutside (layerMem l) s t) (hok : LayerOk l remPos ctr v r t) :
    HtInv cache sk msg pos (l + 1) (remPos / 2 ^ htHeight l) r.1 (s1s ++ [r.2.2.getD (step1Idx l v) 0])
      (oths ++ removeAt (step1Idx l v) r.2.2) (auths ++ htAuthStrip l r.2.1) (ctr :: ctrs) t := by
  obtain ⟨hpcT, hx3T, hx4T, hchT, hctrT, hctrsT, hl1, hl2, hn8, hnO, hnA⟩ := hok
  obtain ⟨hh1, _, hL2, _, hob48, hab3, _, _, habN, hstepO, hstepA, hstepB, _, _, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  have hsI := step1Idx_lt l v
  have hrlen : (removeAt (step1Idx l v) r.2.2).length = htL l - 1 := by
    rw [length_removeAt _ _ (by omega), hl2]
  have keep : ∀ k nd, (k < 8 + l ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) →
      NarrAt s k nd → NarrAt t k nd := fun k nd hk h =>
    BgsOwnerBase.narrAt_keep (by unfold N_NARR; omega) hmem (layerMem_disj l hl k hk) h
  have keepS : ∀ k nd, (k < 8 + l ∨ (61 ≤ k ∧ k < 13 + htOthBase l) ∨ (144 ≤ k ∧ k < 141 + htAuthBase l)) →
      Machine.SigCodec.NarrAtSign s k nd → Machine.SigCodec.NarrAtSign t k nd := fun k nd hk h => by
    unfold Machine.SigCodec.NarrAtSign at h ⊢
    cases hnc : Machine.SigCodec.narrCarryLayer k with
    | none => rw [hnc] at h; exact keep k nd hk h
    | some cl =>
      rw [hnc] at h
      obtain ⟨a0, hM, hS, hN⟩ := h
      exact ⟨a0, hM, hS, keep k a0 hk hN⟩
  refine ⟨hpcT, hstat, hx3T, hx4T, ?_, hchT, by simp [hinv.len1], ?_, ?_, by simp [hinv.len4], ?_, ?_, ?_, ?_⟩
  · rw [hinv.rp, Nat.div_div_eq_div_mul, ← Nat.pow_add, hstepB]
  · rw [List.length_append, hinv.len2, hrlen]; omega
  · rw [List.length_append, hinv.len3, length_htAuthStrip', hl1]; omega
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
      exact keepS _ _ (by omega) (hinv.n3 j hjl)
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
def HtPost (cache : TopCache.Table) (sk : SecretKey) (msg : Message) (pos : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) : Prop :=
  SignStatic cache sk msg t ∧ MemEqOutside htMem s t ∧ RegsPreserved htClob s t ∧
  match res with
  | Sum.inl l => t.pc = Machine.AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
      t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x14b4#64 ∧
      s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4 ∧
      (∀ l < 4, NarrAt t (8 + l) (s1s.getD l 0)) ∧ (∀ j < 80, NarrAt t (61 + j) (oths.getD j 0)) ∧
      (∀ j < 37, Machine.SigCodec.NarrAtSign t (144 + j) (auths.getD j 0)) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) =
          BitVec.ofNat 64 (ctrs.getD l 0 % htWireRadix l) ∧
        ctrs.getD l 0 < HT_RES_SPACE)

def htStepsRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_STEPS (D_LAYERS - (rem + 1)) + htStepsRem rem

def htCyclesRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_CYCLES (D_LAYERS - (rem + 1)) + htCyclesRem rem

theorem htLoop (sk : SecretKey) (msg : Message) (pos : Nat) (hpos : pos < POS_LIMIT) (s0 : MachineState) :
    ∀ (rem : Nat), rem ≤ D_LAYERS → ∀ (remPos : Nat) (cur : Node × Node) (s1s oths auths : List Node)
      (ctrs : List Nat) (s : MachineState),
      HtInv cache sk msg pos (D_LAYERS - rem) remPos cur s1s oths auths ctrs s →
      MemEqOutside htMem s0 s → RegsPreserved htClob s0 s →
      SimRun signImage s (CarryScheme.signHtLoopE cache (skSeedOf sk) rem remPos cur s1s oths auths ctrs) (htStepsRem rem)
        (fun t res c => HtPost cache sk msg pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧ c.cycles ≤ htCyclesRem rem) := by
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
    have hpc : s.pc = 0x135c#64 := by rw [hinv.pc, if_pos hl]
    have hL := htLayer sk msg pos (D_LAYERS - (rem + 1)) remPos cur hl hpos hinv.rp s hpc hinv.st hinv.gp hinv.tp
      (hinv.child hl)
    refine (SimRun.bind hL (m₂ := htStepsRem rem)
      (P₂ := fun _ _ _ t res c => HtPost cache sk msg pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧
        c.cycles ≤ htCyclesRem rem)
      (fun t o c₁ hP _ => ?_)).conseq (by simp only [htStepsRem]; omega) ?_
    · obtain ⟨_, _, hregsL, hmemL, hm⟩ := hP
      have hmemH : MemEqOutside htMem s t := BgsOwnerBase.memEq_sub hmemL (layerMem_sub _ hl)
      have hmem0t : MemEqOutside htMem s0 t := hmem0.trans hmemH
      have hregs0t : RegsPreserved htClob s0 t := hregs0.trans hregsL (fun _ h => h) (fun _ h => h)
      have hstatT : SignStatic cache sk msg t :=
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

def HT_STEPS : Nat := 1 + htStepsRem D_LAYERS
def HT_CYCLES : Nat := 1 + htCyclesRem D_LAYERS

/-- **HT phase of `_start`** (`signCode[214..301)`): from `li gp, 0` (`pc = 0x1358`, the end of the forest phase,
    `tp = pos`, the merged forest children `cur` in `CHILD`) the machine lockstep-simulates
    `signHtLoopE (skSeedOf sk) 4 pos cur [] [] [] []`. A failing layer `l` ends at `memo_reject` with `gp = l`,
    `tp = memoIdx l pos`; success ends at `call pack_sig` (`0x14b4`) with the `4 + 80 + 37` HT nodes in `NARR`
    (pre-strip `InMerkle` nodes in carried `auth[l][0]` slots) and the four HT counters in `CTRS[1..4]`. -/
theorem ht_spec (sk : SecretKey) (msg : Message) (pos : Nat) (cur : Node × Node) (hpos : pos < POS_LIMIT)
    (s : MachineState) (hpc : s.pc = 0x1358#64) (hstat : SignStatic cache sk msg s)
    (htp : s.getReg .x4 = BitVec.ofNat 64 pos) (hch : Machine.BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (CarryScheme.signHtLoopE cache (skSeedOf sk) D_LAYERS pos cur [] [] [] []) HT_STEPS
      (fun t res c => HtPost cache sk msg pos s t res ∧ c.steps ≤ HT_STEPS ∧ c.cycles ≤ HT_CYCLES) := by
  have hst := symRun_reloc tSymLi tIndepLi tcLi s hpc trivial
  set s1 := tSymLi.res.st.toState s (tSymLi.res.pc.eval s + (0x1358#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved tPresLi s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilLi s _
  have hinv : HtInv cache sk msg pos (D_LAYERS - D_LAYERS) pos cur [] [] [] [] s1 := by
    rw [show D_LAYERS - D_LAYERS = 0 from rfl]
    refine ⟨?_, hstat.of_memEqOutside (ranges := []) (hregs1 .x2 (by decide)) (fun a _ => hmem1 a) (by simp), ?_,
      (hregs1 .x4 (by decide)).trans htp, by simp [htBitOffset], fun _ => Machine.BuildTree.ChildAt.of_eq hch hmem1,
      rfl, rfl, rfl, rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by decide +revert),
      fun j hj => absurd hj (by decide +revert), fun j hj => absurd hj (by omega)⟩
    · simp only [s1, SymState.toState_pc, tSymLi.res, E.eval]; decide
    · simp [s1, tSymLi.res, RegFile.get, E.eval]
  have hL := htLoop sk msg pos hpos s D_LAYERS le_rfl pos cur [] [] [] [] s1 hinv (fun a _ => hmem1 a)
    (hregs1.mono (by decide))
  refine (SimRun.steps_then hst hL).conseq (le_of_eq (by rw [show tSymLi.res.steps = 1 from rfl]; rfl)) ?_
  rintro t res c ⟨c', ⟨hpost, hcs, hcc⟩, _, rfl⟩ _
  have e1 : tSymLi.res.steps = 1 := rfl
  have e2 : tSymLi.res.cycles = 1 := rfl
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add, HT_STEPS, e1]; omega
  · simp only [ExecCost.add, HT_CYCLES, e2]; omega

end ShrincsGolfCandidate.Bgs4.CarryMachine.SignHt
