import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSkip
import ShrincsGolfCandidate.Bgs4.Machine.BuildOneLeaf
import ShrincsGolfCandidate.Bgs4.Machine.SignSigCodec
import ShrincsGolfCandidate.Bgs4.Machine.GcHtIface
import ShrincsGolfCandidate.Bgs4.GateCarryFacts

/-!
# Gate-carry hypertree signing

Layers 0 through 2 build the sibling leaf and signing tree on demand. Layer 3
reads the sibling and authentication path from the precomputed top table.
The selected signing leaf uses the shared leaf prologue with its index in a7.
The exact run and its cost bounds are packaged by `ht_specG`.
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
open ShrincsGolfCandidate.Bgs4.Machine.SignTablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.BuildOneLeaf
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 0. `decode_wots` cost parameters (updated to match `SignCodebookHelpers.decodeWots_spec`) -/

def DW_MAX_STEPS : Nat := 320
def DW_MAX_CYCLES : Nat := 500

/-! ### 1. Code slices and blocks -/

/-- `signCode[i, i + n)`. -/
def hb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block tSymLi := symRun {} (hb 207 1) 0x1000#64 4
shrincs_block tSymPre1 := symRun {} (hb 208 15) 0x1000#64 25
shrincs_block tSymPre2 := symRun {} (hb 224 32) 0x1000#64 45
shrincs_block tSymW := symRun {} (hb 256 7) 0x1000#64 14
shrincs_block tSymMv := symRun {} (hb 264 1) 0x1000#64 4
shrincs_block tSymBr1 := symRun {} (hb 266 1) 0x1000#64 4
shrincs_block tSymBr2 := symRun {} (hb 267 1) 0x1000#64 4
shrincs_block tSymJWr := symRun {} (hb 268 1) 0x1000#64 4
shrincs_block tSymJNo := symRun {} (hb 269 1) 0x1000#64 4
shrincs_block tSymNoneA := symRun {} ((signStubs.drop 0).take 2) 0x1000#64 6
shrincs_block tSymNoneB := symRun {} ((signStubs.drop 2).take 4) 0x1000#64 8
shrincs_block tSymNoneC := symRun {} ((signStubs.drop 6).take 3) 0x1000#64 7
shrincs_block tSymNoneF := symRun {} ((signStubs.drop 9).take 1) 0x1000#64 4
shrincs_block tSymWrA := symRun {} ((signStubs.drop 10).take 2) 0x1000#64 6
shrincs_block tSymWrB := symRun {} ((signStubs.drop 12).take 4) 0x1000#64 8
shrincs_block tSymLoopJ := symRun {} ((signStubs.drop 16).take 1) 0x1000#64 4
shrincs_block tSymFailJ := symRun {} ((signStubs.drop 17).take 1) 0x1000#64 4
shrincs_block tSymOk1 := symRun {} (hb 271 6) 0x1000#64 10
shrincs_block tSymOkJ := symRun {} (hb 277 1) 0x1000#64 4
shrincs_block tSymStore := symRun {} ((signStubs.drop 18).take 4) 0x1000#64 8
shrincs_block tSymOk2 := symRun {} (hb 278 6) 0x1000#64 10
shrincs_block tSymPost := symRun {} (hb 285 4) 0x1000#64 8

theorem tIndepLi : allPcIndep (hb 207 1) = true := rfl
theorem tIndepPre1 : allPcIndep (hb 208 15) = true := rfl
theorem tIndepPre2 : allPcIndep (hb 224 32) = true := rfl
theorem tIndepW : allPcIndep (hb 256 7) = true := rfl
theorem tIndepMv : allPcIndep (hb 264 1) = true := rfl
theorem tIndepBr1 : allPcIndep (hb 266 1) = true := rfl
theorem tIndepBr2 : allPcIndep (hb 267 1) = true := rfl
theorem tIndepJWr : allPcIndep (hb 268 1) = true := rfl
theorem tIndepJNo : allPcIndep (hb 269 1) = true := rfl
theorem tIndepNoneA : allPcIndep ((signStubs.drop 0).take 2) = true := rfl
theorem tIndepNoneB : allPcIndep ((signStubs.drop 2).take 4) = true := rfl
theorem tIndepNoneC : allPcIndep ((signStubs.drop 6).take 3) = true := rfl
theorem tIndepNoneF : allPcIndep ((signStubs.drop 9).take 1) = true := rfl
theorem tIndepWrA : allPcIndep ((signStubs.drop 10).take 2) = true := rfl
theorem tIndepWrB : allPcIndep ((signStubs.drop 12).take 4) = true := rfl
theorem tIndepLoopJ : allPcIndep ((signStubs.drop 16).take 1) = true := rfl
theorem tIndepFailJ : allPcIndep ((signStubs.drop 17).take 1) = true := rfl
theorem tIndepOk1 : allPcIndep (hb 271 6) = true := rfl
theorem tIndepOkJ : allPcIndep (hb 277 1) = true := rfl
theorem tIndepStore : allPcIndep ((signStubs.drop 18).take 4) = true := rfl
theorem tIndepOk2 : allPcIndep (hb 278 6) = true := rfl
theorem tIndepPost : allPcIndep (hb 285 4) = true := rfl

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

theorem tcLi : CodeAt signImage 0x133c#64 (hb 207 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre1 : CodeAt signImage 0x1340#64 (hb 208 15) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcChbol : CodeAt signImage 0x137c#64 (hb 223 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre2 : CodeAt signImage 0x1380#64 (hb 224 32) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcW : CodeAt signImage 0x1400#64 (hb 256 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcEcall : CodeAt signImage 0x141c#64 (hb 263 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcMv : CodeAt signImage 0x1420#64 (hb 264 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCdw : CodeAt signImage 0x1424#64 (hb 265 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr1 : CodeAt signImage 0x1428#64 (hb 266 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr2 : CodeAt signImage 0x142c#64 (hb 267 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJWr : CodeAt signImage 0x1430#64 (hb 268 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJNo : CodeAt signImage 0x1434#64 (hb 269 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcNoneA : CodeAt signImage 0x2990#64 ((signStubs.drop 0).take 2) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 0 2 (by decide)
theorem tcNoneB : CodeAt signImage 0x2998#64 ((signStubs.drop 2).take 4) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 2 4 (by decide)
theorem tcNoneC : CodeAt signImage 0x29a8#64 ((signStubs.drop 6).take 3) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 6 3 (by decide)
theorem tcNoneF : CodeAt signImage 0x29b4#64 ((signStubs.drop 9).take 1) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 9 1 (by decide)
theorem tcWrA : CodeAt signImage 0x29b8#64 ((signStubs.drop 10).take 2) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 10 2 (by decide)
theorem tcWrB : CodeAt signImage 0x29c0#64 ((signStubs.drop 12).take 4) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 12 4 (by decide)
theorem tcLoopJ : CodeAt signImage 0x29d0#64 ((signStubs.drop 16).take 1) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 16 1 (by decide)
theorem tcFailJ : CodeAt signImage 0x29d4#64 ((signStubs.drop 17).take 1) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 17 1 (by decide)
theorem tcOk1 : CodeAt signImage 0x143c#64 (hb 271 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOkJ : CodeAt signImage 0x1454#64 (hb 277 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcStore : CodeAt signImage 0x29d8#64 ((signStubs.drop 18).take 4) :=
  CodeAt.sub AutoLayout.codeAt_SG_stubs 18 4 (by decide)
theorem tcOk2 : CodeAt signImage 0x1458#64 (hb 278 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCbt : CodeAt signImage 0x1470#64 (hb 284 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPost : CodeAt signImage 0x1474#64 (hb 285 4) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_htLoop : AutoLayout.SG_PC_sign_ht_loop = 0x1340#64 := rfl
theorem pc_hwLoop : AutoLayout.SG_PC_sign_hwots_loop = 0x1400#64 := rfl
theorem pc_hwOk : AutoLayout.SG_PC_sign_hwots_ok = 0x143c#64 := rfl
theorem pc_memoReject : AutoLayout.SG_PC_memo_reject = 0x2454#64 := rfl

/-! #### Gate carry: the layer-`3` stubs (`gsib` `1767..1775`, `gtree` `1776..1803`, `gl3` `1804..1813`) -/

shrincs_block tSymGsA := symRun {} (hb 1508 2) 0x1000#64 4
shrincs_block tSymGsB := symRun {} (hb 1510 6) 0x1000#64 10
shrincs_block tSymGtA := symRun {} (hb 1517 2) 0x1000#64 4
shrincs_block tSymGtB := symRun {} (hb 1519 2) 0x1000#64 4
shrincs_block tSymGcp := symRun {} (hb 1521 21) 0x1000#64 30
shrincs_block tSymTrl := symRun {} (hb 1544 2) 0x1000#64 4
shrincs_block tSymGl3 := symRun {} (hb 1626 10) 0x1000#64 14

theorem tIndepGsA : allPcIndep (hb 1508 2) = true := rfl
theorem tIndepGsB : allPcIndep (hb 1510 6) = true := rfl
theorem tIndepGtA : allPcIndep (hb 1517 2) = true := rfl
theorem tIndepGtB : allPcIndep (hb 1519 2) = true := rfl
theorem tIndepGcp : allPcIndep (hb 1521 21) = true := rfl
theorem tIndepTrl : allPcIndep (hb 1544 2) = true := rfl
theorem tIndepGl3 : allPcIndep (hb 1626 10) = true := rfl

theorem tPresGsA : regFilePreserved [.x5] tSymGsA.res.st.regs = true := rfl
theorem tPresGsB : regFilePreserved [.x5, .x6, .x14, .x15, .x16] tSymGsB.res.st.regs = true := rfl
theorem tPresGtA : regFilePreserved [.x5] tSymGtA.res.st.regs = true := rfl
theorem tPresGtB : regFilePreserved [.x7, .x28] tSymGtB.res.st.regs = true := rfl
theorem tPresGcp : regFilePreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28] tSymGcp.res.st.regs = true := rfl
theorem tPresTrl : regFilePreserved [.x19] tSymTrl.res.st.regs = true := rfl
theorem tPresGl3 : regFilePreserved [.x2, .x17, .x19, .x22] tSymGl3.res.st.regs = true := rfl

theorem tMemNilGsA : tSymGsA.res.st.mem = [] := rfl
theorem tMemNilGsB : tSymGsB.res.st.mem = [] := rfl
theorem tMemNilGtA : tSymGtA.res.st.mem = [] := rfl
theorem tMemNilGtB : tSymGtB.res.st.mem = [] := rfl
theorem tMemNilTrl : tSymTrl.res.st.mem = [] := rfl

theorem tcGsA : CodeAt signImage 0x2790#64 (hb 1508 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGsB : CodeAt signImage 0x2798#64 (hb 1510 6) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGsRet : CodeAt signImage 0x27b0#64 (hb 1516 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGtA : CodeAt signImage 0x27b4#64 (hb 1517 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGtB : CodeAt signImage 0x27bc#64 (hb 1519 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGcp : CodeAt signImage 0x27c4#64 (hb 1521 21) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
shrincs_block tSymGarg := symRun {} (hb 1542 1) 0x1000#64 5
theorem tIndepGarg : allPcIndep (hb 1542 1) = true := rfl
theorem tPresGarg : regFilePreserved [.x17] tSymGarg.res.st.regs = true := rfl
theorem tMemNilGarg : tSymGarg.res.st.mem = [] := rfl
theorem tcGarg : CodeAt signImage 0x2818#64 (hb 1542 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGcall : CodeAt signImage 0x281c#64 (hb 1543 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcTrl : CodeAt signImage 0x2820#64 (hb 1544 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcGl3 : CodeAt signImage 0x2968#64 (hb 1626 10) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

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
  have hpos : 0 < auth.length := by omega
  rw [getD_htAuthStrip' l auth h hpos]
  unfold SignSigCodec.NarrAtSign
  by_cases hz : h = 0
  · subst hz
    simp only [Nat.add_zero, ↓reduceIte, narrCarryLayer_htAuth0 l hl]
    exact ⟨auth.getD 0 0, (hauth 0 hh).2, rfl, (hauth 0 hh).1⟩
  · simp only [hz, ↓reduceIte, narrCarryLayer_htAuth_pos l h hl (by omega) hh]
    exact (hauth h hh).1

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
    (hr : ∀ r ∈ ranges, r.2 ≤ 0x20000 ∨ 0x28000 ≤ r.1) : GcTable.TblAt t tbl := by
  intro k j hk hj
  have hP := two_pow_9sub_le k
  have hout : ∀ off, off < 32 → ∀ rng ∈ ranges,
      (GcTable.tblW k j off).toNat < rng.1 ∨ rng.2 ≤ (GcTable.tblW k j off).toNat := by
    intro off hoff rng hrng
    rw [tblW_toNat k j off hj hoff]
    rcases hr rng hrng with h1 | h1 <;> omega
  obtain ⟨h0, h8, h16⟩ := h k j hk hj
  exact ⟨(hm _ (hout 0 (by omega))).trans h0, (hm _ (hout 8 (by omega))).trans h8,
    (hm _ (hout 16 (by omega))).trans h16⟩

theorem not_mem_of_sub {r : Reg} {l1 l2 : List Reg} (h : r ∉ l2) (hsub : ∀ x ∈ l1, x ∈ l2) : r ∉ l1 :=
  fun h1 => h (hsub r h1)

theorem bv_sh5 : (5#64 : Word).toNat % 64 = 5 := rfl

/-- `gsib` load address: `(s6 << 5) + 0x24000 + off` is `TBL` node `(0, s6)`. -/
theorem gsib_addr (j c off : Nat) (hc : c = 147456 + off) :
    BitVec.ofNat 64 j <<< ((5#64 : Word).toNat % 64) + BitVec.ofNat 64 c = GcTable.tblW 0 j off := by
  subst hc
  rw [bv_sh5, bv_ofNat_shl, bv_ofNat_add]
  unfold GcTable.tblW GcTable.TBL_BASE; congr 1
  rw [show 2 ^ (9 - 0) = 512 from rfl]; omega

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
    (BitVec.ofNat 64 ab + BitVec.ofNat 64 k) <<< ((5#64 : Word).toNat % 64) + BitVec.ofNat 64 c = narrW (ab + k) off := by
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

/-- One HT layer of `signHtLoopEG` (sibling leaf carry, counter search, then the layer tree), without recursion. -/
def htLayerMG (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (l remPos : Nat) (cur : Node × Node) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let leaf := remPos % 2 ^ htHeight l
  let tree := remPos / 2 ^ htHeight l
  let sibAns ← sibLeafG skSeed tbl l tree (leaf ^^^ 1)
  let targetCarry := auth0Carry l (merkleNodeOf sibAns.1)
  let found ← resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
    (decodeHWotsCarry l) targetCarry (htWireRadix l) HT_CANDS (htMaxCtr l) 0 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← htLayerSignG skSeed tbl l tree leaf (htVf vHt)
      pure (some (ctrL, vHt, r))

theorem signHtLoopEG_succ (skSeed : BitVec 128) (tbl : Nat → Nat → BitVec 256) (rem remPos : Nat)
    (cur : Node × Node) (s1s oths auths : List Node) (ctrs : List Nat) :
    signHtLoopEG skSeed tbl (rem + 1) remPos cur s1s oths auths ctrs =
      (htLayerMG skSeed tbl (D_LAYERS - (rem + 1)) remPos cur >>= fun o =>
        match o with
        | none => pure (Sum.inl (D_LAYERS - (rem + 1)))
        | some (ctrL, vHt, r) =>
            signHtLoopEG skSeed tbl rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) r.1
              (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
              (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) r.2.2)
              (auths ++ htAuthStrip (D_LAYERS - (rem + 1)) r.2.1) (ctrL :: ctrs)) := by
  simp only [signHtLoopEG, htLayerMG, bind_assoc]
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
  rcases hr with rfl | rfl | rfl <;> simp [StaticFree, SIGN_SEL_LO]

theorem hwTrial (sk : SecretKey) (msg : Message) (l tree leaf ctr targetCarry : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) (htc : targetCarry < htCarryT l) (s : MachineState)
    (hpc : s.pc = 0x1400#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx9 : s.getReg .x9 = hwBase l leaf cur)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 targetCarry) (htail : HbufTail s tree cur) :
    SimRun signImage s (hQuery (wireHWots l tree leaf ctr cur.1 cur.2)) (14 + DW_MAX_STEPS)
      (fun t ans c =>
        c.steps ≤ 14 + DW_MAX_STEPS ∧ c.cycles ≤ 14 + DW_MAX_CYCLES + ORACLE_QUERY_RISCV_CYCLES ∧
        RegsPreserved hwClobT s t ∧ MemEqOutside hwMem s t ∧
        match decodeHWotsCarry l ans with
        | none => t.pc = 0x1434#64
        | some (v, c0) =>
            if c0 = targetCarry then
              t.pc = 0x143c#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
              ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i
            else t.pc = 0x1430#64) := by
  have hTlt : htCarryT l < 2 ^ 64 := by interval_cases l <;> decide
  have hst1 := symRun_reloc tSymW tIndepW tcW s hpc trivial
  set s1 := tSymW.res.st.toState s (tSymW.res.pc.eval s + (0x1400#64 - 0x1000#64))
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
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 4136#64 by decide, hmt _ (by decide), htail.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 4144#64 by decide, hmt _ (by decide), htail.2.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 4152#64 by decide, hmt _ (by decide), htail.2.2.2.2.2.2]; rfl
  have hPreHash := SimRun.steps_then hst1 (SimRun.of_hash hfE hs1_x5 hvalid hquery)
  refine (SignHMsg.SimRun.then_steps_var (M := 4 + DW_MAX_STEPS) hPreHash ?_).conseq
    (by simp only [tSymW.res]; omega) (fun _ _ _ h _ => h)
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
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SIGN_SEL_LO])
  obtain ⟨t5, n5, c5, hst5, hn5, hc5, hdw⟩ :=
    decodeWots_spec codeAt_decodeWots_sign l hl ans s4 rfl ((hs4r .x10 (by decide)).trans hs3_x10) hstat4.ht
      ((hs4m _).trans hw.1) ((hs4m _).trans hw.2.1) ((hs4m _).trans hw.2.2.1)
  obtain ⟨hpc5, hfound5, hnone5, hregs5, hmem5⟩ := hdw
  have hpc5' : t5.pc = 0x1428#64 := by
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
  set t6 := tSymBr1.res.st.toState t5 (tSymBr1.res.pc.eval t5 + (0x1428#64 - 0x1000#64))
  have hregs6 : RegsPreserved [] t5 t6 := SymState.regsPreserved tPresBr1 t5 _
  have hmem6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil tMemNilBr1 t5 _
  cases hcar : decodeHWotsCarry l ans with
  | none =>
    have h10 := hnone5 hcar
    have hpc6 : t6.pc = 0x1434#64 := by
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
    have hpc6 : t6.pc = 0x142c#64 := by
      simp only [t6, SymState.toState_pc, tSymBr1.res, E.eval, CmpOp.eval, h10]; decide
    -- `beq a2, s6, sign_hwots_ok`
    have hst7 := symRun_reloc tSymBr2 tIndepBr2 tcBr2 t6 hpc6 trivial
    set t7 := tSymBr2.res.st.toState t6 (tSymBr2.res.pc.eval t6 + (0x142c#64 - 0x1000#64))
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
    (hpc : t.pc = 0x1434#64) (htx8 : t.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l))
    (htx21 : t.getReg .x21 = BitVec.ofNat 64 (fuel' + 1)) :
    (fuel' = 0 →
      ∃ tF, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymFailJ.res.steps)
        (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymFailJ.res.cycles) tF ∧
        tF.pc = 0x2454#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a) ∧
    (∀ f'', fuel' = f'' + 1 →
      (j + 1 < HT_CANDS →
        ∃ tL, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymNoneB.res.steps + tSymLoopJ.res.steps)
          (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymNoneB.res.cycles + tSymLoopJ.res.cycles) tL ∧
          tL.pc = 0x1400#64 ∧ tL.getReg .x8 = BitVec.ofNat 64 (r + (j + 1) * htWireRadix l) ∧
          tL.getReg .x21 = BitVec.ofNat 64 (f'' + 1) ∧ RegsPreserved hwClob t tL ∧ ∀ a, tL.getMem a = t.getMem a) ∧
      (¬ j + 1 < HT_CANDS →
        (r + 1 < htWireRadix l →
          ∃ tL, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymNoneB.res.steps + tSymNoneC.res.steps + tSymLoopJ.res.steps)
            (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymNoneB.res.cycles + tSymNoneC.res.cycles + tSymLoopJ.res.cycles) tL ∧
            tL.pc = 0x1400#64 ∧ tL.getReg .x8 = BitVec.ofNat 64 (r + 1) ∧
            tL.getReg .x21 = BitVec.ofNat 64 (f'' + 1) ∧ RegsPreserved hwClob t tL ∧ ∀ a, tL.getMem a = t.getMem a) ∧
        (¬ r + 1 < htWireRadix l →
          ∃ tF, Steps signImage t (tSymJNo.res.steps + tSymNoneA.res.steps + tSymNoneB.res.steps + tSymNoneC.res.steps + tSymNoneF.res.steps)
            (tSymJNo.res.cycles + tSymNoneA.res.cycles + tSymNoneB.res.cycles + tSymNoneC.res.cycles + tSymNoneF.res.cycles) tF ∧
            tF.pc = 0x2454#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a))) := by
  have hReq : htWireRadix l = 278528 := rfl
  have hKeq : HT_CANDS = 7 := rfl
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  have hdecF : (BitVec.ofNat 64 (fuel' + 1) + 0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 fuel' :=
    bv_dec_succ fuel' (lt_of_le_of_lt (hfle.trans hmax) (by norm_num))
  have hstJ0 := symRun_reloc tSymJNo tIndepJNo tcJNo t hpc trivial
  set t0 := tSymJNo.res.st.toState t (tSymJNo.res.pc.eval t + (0x1434#64 - 0x1000#64))
  have hpc0 : t0.pc = 0x2990#64 := by simp only [t0, SymState.toState_pc, tSymJNo.res, E.eval]; decide
  have hregs0 : RegsPreserved [] t t0 := SymState.regsPreserved tPresJNo t _
  have hmem0 : ∀ a, t0.getMem a = t.getMem a := SymState.memEq_of_nil tMemNilJNo t _
  have ht0_21 : t0.getReg .x21 = BitVec.ofNat 64 (fuel' + 1) := (hregs0 .x21 (by simp)).trans htx21
  have ht0_8 : t0.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregs0 .x8 (by simp)).trans htx8
  have hstA := symRun_reloc tSymNoneA tIndepNoneA tcNoneA t0 hpc0 trivial
  set tA := tSymNoneA.res.st.toState t0 (tSymNoneA.res.pc.eval t0 + (0x2990#64 - 0x1000#64))
  have hregsA : RegsPreserved [.x21] t0 tA := SymState.regsPreserved tPresNoneA t0 _
  have hmemA : ∀ a, tA.getMem a = t0.getMem a := SymState.memEq_of_nil tMemNilNoneA t0 _
  have htA_21 : tA.getReg .x21 = BitVec.ofNat 64 fuel' := by
    simp only [tA, SymState.toState_getReg, tSymNoneA.res, RegFile.get, E.eval, BinOp.eval, ht0_21]; exact hdecF
  have htA_8 : tA.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregsA .x8 (by decide)).trans ht0_8
  have hrA : RegsPreserved hwClob t tA := hregs0.trans hregsA (by simp) (by decide)
  have hmA : ∀ a, tA.getMem a = t.getMem a := fun a => (hmemA a).trans (hmem0 a)
  constructor
  · intro hf0; subst hf0
    have hpcA : tA.pc = 0x29d4#64 := by
      simp only [tA, SymState.toState_pc, tSymNoneA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF]; decide
    have hstF := symRun_reloc tSymFailJ tIndepFailJ tcFailJ tA hpcA trivial
    set tF := tSymFailJ.res.st.toState tA (tSymFailJ.res.pc.eval tA + (0x29d4#64 - 0x1000#64))
    exact ⟨tF, (hstJ0.trans hstA).trans hstF,
      by simp only [tF, SymState.toState_pc, tSymFailJ.res, E.eval]; decide,
      hrA.trans (SymState.regsPreserved tPresFailJ tA _) (fun _ h => h) (by simp),
      fun a => (SymState.memEq_of_nil tMemNilFailJ tA _ a).trans (hmA a)⟩
  · intro f'' hfs; subst hfs
    have hne0 : (BitVec.ofNat 64 (f'' + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hpcA : tA.pc = 0x2998#64 := by
      simp only [tA, SymState.toState_pc, tSymNoneA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF, hne0,
        Bool.false_eq_true, ↓reduceIte]; decide
    have hstB := symRun_reloc tSymNoneB tIndepNoneB tcNoneB tA hpcA trivial
    set tB := tSymNoneB.res.st.toState tA (tSymNoneB.res.pc.eval tA + (0x2998#64 - 0x1000#64))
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
      have hpcB : tB.pc = 0x29d0#64 := by
        simp only [tB, SymState.toState_pc, tSymNoneB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, haddB, hultB,
          hj', decide_true, ↓reduceIte]; decide
      have hstL := symRun_reloc tSymLoopJ tIndepLoopJ tcLoopJ tB hpcB trivial
      set tL := tSymLoopJ.res.st.toState tB (tSymLoopJ.res.pc.eval tB + (0x29d0#64 - 0x1000#64))
      exact ⟨tL, ((hstJ0.trans hstA).trans hstB).trans hstL,
        by simp only [tL, SymState.toState_pc, tSymLoopJ.res, E.eval]; decide,
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x8 (by simp), htB_8],
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x21 (by simp), hregsB .x21 (by decide), htA_21],
        hrB.trans (SymState.regsPreserved tPresLoopJ tB _) (fun _ h => h) (by simp),
        fun a => (SymState.memEq_of_nil tMemNilLoopJ tB _ a).trans (hmB a)⟩
    · intro hj'
      have hj6 : j = 6 := by rw [hKeq] at hj hj'; omega
      have hpcB : tB.pc = 0x29a8#64 := by
        simp only [tB, SymState.toState_pc, tSymNoneB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, haddB, hultB,
          hj', decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hstC := symRun_reloc tSymNoneC tIndepNoneC tcNoneC tB hpcB trivial
      set tC := tSymNoneC.res.st.toState tB (tSymNoneC.res.pc.eval tB + (0x29a8#64 - 0x1000#64))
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
        have hpcC : tC.pc = 0x29d0#64 := by
          simp only [tC, SymState.toState_pc, tSymNoneC.res, E.eval, BinOp.eval, CmpOp.eval, htB_8, htB_6, htB_5,
            hsubC, hultC, hr', decide_true, ↓reduceIte]; decide
        have hstL := symRun_reloc tSymLoopJ tIndepLoopJ tcLoopJ tC hpcC trivial
        set tL := tSymLoopJ.res.st.toState tC (tSymLoopJ.res.pc.eval tC + (0x29d0#64 - 0x1000#64))
        exact ⟨tL, (((hstJ0.trans hstA).trans hstB).trans hstC).trans hstL,
          by simp only [tL, SymState.toState_pc, tSymLoopJ.res, E.eval]; decide,
          by rw [SymState.regsPreserved tPresLoopJ tC _ .x8 (by simp), htC_8],
          by rw [SymState.regsPreserved tPresLoopJ tC _ .x21 (by simp), hregsC .x21 (by decide), hregsB .x21 (by decide), htA_21],
          hrC.trans (SymState.regsPreserved tPresLoopJ tC _) (fun _ h => h) (by simp),
          fun a => (SymState.memEq_of_nil tMemNilLoopJ tC _ a).trans (hmC a)⟩
      · intro hr'
        have hpcC : tC.pc = 0x29b4#64 := by
          simp only [tC, SymState.toState_pc, tSymNoneC.res, E.eval, BinOp.eval, CmpOp.eval, htB_8, htB_6, htB_5,
            hsubC, hultC, hr', decide_false, Bool.false_eq_true, ↓reduceIte]; decide
        have hstF := symRun_reloc tSymNoneF tIndepNoneF tcNoneF tC hpcC trivial
        set tF := tSymNoneF.res.st.toState tC (tSymNoneF.res.pc.eval tC + (0x29b4#64 - 0x1000#64))
        exact ⟨tF, (((hstJ0.trans hstA).trans hstB).trans hstC).trans hstF,
          by simp only [tF, SymState.toState_pc, tSymNoneF.res, E.eval]; decide,
          hrC.trans (SymState.regsPreserved tPresNoneF tC _) (fun _ h => h) (by simp),
          fun a => (SymState.memEq_of_nil tMemNilNoneF tC _ a).trans (hmC a)⟩

set_option maxRecDepth 100000 in
private theorem hwStepWrong (l fuel' r j : Nat) (hr : r < htWireRadix l) (hj : j < HT_CANDS)
    (hfle : fuel' + 1 ≤ htMaxCtr l) (t : MachineState)
    (hpc : t.pc = 0x1430#64) (htx8 : t.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l))
    (htx21 : t.getReg .x21 = BitVec.ofNat 64 (fuel' + 1)) :
    (fuel' = 0 →
      ∃ tF, Steps signImage t (tSymJWr.res.steps + tSymWrA.res.steps + tSymFailJ.res.steps)
        (tSymJWr.res.cycles + tSymWrA.res.cycles + tSymFailJ.res.cycles) tF ∧
        tF.pc = 0x2454#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a) ∧
    (∀ f'', fuel' = f'' + 1 →
      (r + 1 < htWireRadix l →
        ∃ tL, Steps signImage t (tSymJWr.res.steps + tSymWrA.res.steps + tSymWrB.res.steps + tSymLoopJ.res.steps)
          (tSymJWr.res.cycles + tSymWrA.res.cycles + tSymWrB.res.cycles + tSymLoopJ.res.cycles) tL ∧
          tL.pc = 0x1400#64 ∧ tL.getReg .x8 = BitVec.ofNat 64 (r + 1) ∧
          tL.getReg .x21 = BitVec.ofNat 64 (f'' + 1) ∧ RegsPreserved hwClob t tL ∧ ∀ a, tL.getMem a = t.getMem a) ∧
      (¬ r + 1 < htWireRadix l →
        ∃ tF, Steps signImage t (tSymJWr.res.steps + tSymWrA.res.steps + tSymWrB.res.steps + tSymFailJ.res.steps)
          (tSymJWr.res.cycles + tSymWrA.res.cycles + tSymWrB.res.cycles + tSymFailJ.res.cycles) tF ∧
          tF.pc = 0x2454#64 ∧ RegsPreserved hwClob t tF ∧ ∀ a, tF.getMem a = t.getMem a)) := by
  have hReq : htWireRadix l = 278528 := rfl
  have hKeq : HT_CANDS = 7 := rfl
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  have hdecF : (BitVec.ofNat 64 (fuel' + 1) + 0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 fuel' :=
    bv_dec_succ fuel' (lt_of_le_of_lt (hfle.trans hmax) (by norm_num))
  have hstJ0 := symRun_reloc tSymJWr tIndepJWr tcJWr t hpc trivial
  set t0 := tSymJWr.res.st.toState t (tSymJWr.res.pc.eval t + (0x1430#64 - 0x1000#64))
  have hpc0 : t0.pc = 0x29b8#64 := by simp only [t0, SymState.toState_pc, tSymJWr.res, E.eval]; decide
  have hregs0 : RegsPreserved [] t t0 := SymState.regsPreserved tPresJWr t _
  have hmem0 : ∀ a, t0.getMem a = t.getMem a := SymState.memEq_of_nil tMemNilJWr t _
  have ht0_21 : t0.getReg .x21 = BitVec.ofNat 64 (fuel' + 1) := (hregs0 .x21 (by simp)).trans htx21
  have ht0_8 : t0.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregs0 .x8 (by simp)).trans htx8
  have hstA := symRun_reloc tSymWrA tIndepWrA tcWrA t0 hpc0 trivial
  set tA := tSymWrA.res.st.toState t0 (tSymWrA.res.pc.eval t0 + (0x29b8#64 - 0x1000#64))
  have hregsA : RegsPreserved [.x21] t0 tA := SymState.regsPreserved tPresWrA t0 _
  have hmemA : ∀ a, tA.getMem a = t0.getMem a := SymState.memEq_of_nil tMemNilWrA t0 _
  have htA_21 : tA.getReg .x21 = BitVec.ofNat 64 fuel' := by
    simp only [tA, SymState.toState_getReg, tSymWrA.res, RegFile.get, E.eval, BinOp.eval, ht0_21]; exact hdecF
  have htA_8 : tA.getReg .x8 = BitVec.ofNat 64 (r + j * htWireRadix l) := (hregsA .x8 (by decide)).trans ht0_8
  have hrA : RegsPreserved hwClob t tA := hregs0.trans hregsA (by simp) (by decide)
  have hmA : ∀ a, tA.getMem a = t.getMem a := fun a => (hmemA a).trans (hmem0 a)
  constructor
  · intro hf0; subst hf0
    have hpcA : tA.pc = 0x29d4#64 := by
      simp only [tA, SymState.toState_pc, tSymWrA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF]; decide
    have hstF := symRun_reloc tSymFailJ tIndepFailJ tcFailJ tA hpcA trivial
    set tF := tSymFailJ.res.st.toState tA (tSymFailJ.res.pc.eval tA + (0x29d4#64 - 0x1000#64))
    exact ⟨tF, (hstJ0.trans hstA).trans hstF,
      by simp only [tF, SymState.toState_pc, tSymFailJ.res, E.eval]; decide,
      hrA.trans (SymState.regsPreserved tPresFailJ tA _) (fun _ h => h) (by simp),
      fun a => (SymState.memEq_of_nil tMemNilFailJ tA _ a).trans (hmA a)⟩
  · intro f'' hfs; subst hfs
    have hne0 : (BitVec.ofNat 64 (f'' + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hpcA : tA.pc = 0x29c0#64 := by
      simp only [tA, SymState.toState_pc, tSymWrA.res, E.eval, BinOp.eval, CmpOp.eval, ht0_21, hdecF, hne0,
        Bool.false_eq_true, ↓reduceIte]; decide
    have hstB := symRun_reloc tSymWrB tIndepWrB tcWrB tA hpcA trivial
    set tB := tSymWrB.res.st.toState tA (tSymWrB.res.pc.eval tA + (0x29c0#64 - 0x1000#64))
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
      have hpcB : tB.pc = 0x29d0#64 := by
        simp only [tB, SymState.toState_pc, tSymWrB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, hremB, hgeuB,
          hr', not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hstL := symRun_reloc tSymLoopJ tIndepLoopJ tcLoopJ tB hpcB trivial
      set tL := tSymLoopJ.res.st.toState tB (tSymLoopJ.res.pc.eval tB + (0x29d0#64 - 0x1000#64))
      exact ⟨tL, ((hstJ0.trans hstA).trans hstB).trans hstL,
        by simp only [tL, SymState.toState_pc, tSymLoopJ.res, E.eval]; decide,
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x8 (by simp), htB_8],
        by rw [SymState.regsPreserved tPresLoopJ tB _ .x21 (by simp), hregsB .x21 (by decide), htA_21],
        hrB.trans (SymState.regsPreserved tPresLoopJ tB _) (fun _ h => h) (by simp),
        fun a => (SymState.memEq_of_nil tMemNilLoopJ tB _ a).trans (hmB a)⟩
    · intro hr'
      have hpcB : tB.pc = 0x29d4#64 := by
        simp only [tB, SymState.toState_pc, tSymWrB.res, E.eval, BinOp.eval, CmpOp.eval, htA_8, hremB, hgeuB,
          hr', not_false_eq_true, decide_true, ↓reduceIte]; decide
      have hstF := symRun_reloc tSymFailJ tIndepFailJ tcFailJ tB hpcB trivial
      set tF := tSymFailJ.res.st.toState tB (tSymFailJ.res.pc.eval tB + (0x29d4#64 - 0x1000#64))
      exact ⟨tF, ((hstJ0.trans hstA).trans hstB).trans hstF,
        by simp only [tF, SymState.toState_pc, tSymFailJ.res, E.eval]; decide,
        hrB.trans (SymState.regsPreserved tPresFailJ tB _) (fun _ h => h) (by simp),
        fun a => (SymState.memEq_of_nil tMemNilFailJ tB _ a).trans (hmB a)⟩

theorem hwSearch (sk : SecretKey) (msg : Message) (l tree leaf targetCarry : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (htc : targetCarry < htCarryT l) :
    ∀ (fuel r j : Nat) (s : MachineState), 1 ≤ fuel → fuel ≤ htMaxCtr l →
      r < htWireRadix l → j < HT_CANDS →
      s.pc = 0x1400#64 → SignStatic sk msg s → s.getReg .x3 = BitVec.ofNat 64 l →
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
          | none => t.pc = 0x2454#64
          | some (ctrL, v) => ctrL < HT_RES_SPACE ∧ t.pc = 0x143c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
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
        | none => t.pc = 0x2454#64
        | some (ctrL, v) => ctrL < HT_RES_SPACE ∧ t.pc = 0x143c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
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
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (SIGN_SEL_LO - 32, SIGN_SEL_LO)]

def preClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x26, .x27, .x28, .x29, .x30, .x31]

theorem staticFree_preMem : ∀ r ∈ preMem, StaticFree r := by
  intro r hr
  simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp only [StaticFree, SIGN_SEL_LO]; omega)

/-- `signCode[232..265)` after the sibling leaf (`a4..a6` = its node, back at word `232`): `s6 = auth0Carry`,
    the `HBUF` tail, `s1 = w0` base, `s0 = 0`. -/
theorem htPreTail (sk : SecretKey) (msg : Message) (l tree leaf : Nat) (cur : Node × Node) (sib : BitVec 256)
    (hl : l < 4) (s3 : MachineState) (hpc3 : s3.pc = 0x1380#64) (hstat3 : SignStatic sk msg s3)
    (hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 l) (hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 leaf) (h15 : s3.getReg .x15 = nodeLo1 (merkleNodeOf sib))
    (hch3 : BuildTree.ChildAt s3 cur.1 cur.2) :
    ∃ u, Steps signImage s3 32 35 u ∧ u.pc = 0x1400#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x22, .x28, .x29] s3 u ∧ MemEqOutside [(0x1008, 0x1040)] s3 u ∧
      u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l leaf cur ∧
      u.getReg .x22 = BitVec.ofNat 64 (auth0Carry l (merkleNodeOf sib)) ∧ HbufTail u tree cur := by
  obtain ⟨_, _, _, _, _, _, mT, mRL⟩ := htp_mem s3 l hl hstat3.ht
  have hobl2 : tSymPre2.res.obligs s3 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymPre2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_x3]; decide)
  have hst4 := symRun_reloc tSymPre2 tIndepPre2 tcPre2 s3 hpc3 hobl2
  set u := tSymPre2.res.st.toState s3 (tSymPre2.res.pc.eval s3 + (0x1380#64 - 0x1000#64))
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
  refine ⟨u, Steps.of_eq hst4 rfl rfl, by simp only [u, SymState.toState_pc, tSymPre2.res, E.eval]; decide,
    hregs4, hmem4, by simp [u, tSymPre2.res, RegFile.get, E.eval], ?_, ?_, ?_⟩
  · have hc16 : s3.getMem 10832#64 = BitVec.ofNat 64 (nodeHiBit cur.1) := hch3.2.2.1
    have hc48 : s3.getMem 10864#64 = BitVec.ofNat 64 (nodeHiBit cur.2) := hch3.2.2.2.2.2
    simp only [u, SymState.toState_getReg, tSymPre2.res, RegFile.get, E.eval, BinOp.eval, sh1, sh8, sh12, sh48]
    rw [hc16, hc48, hs3_x3, hs3_20]; rfl
  · simp only [u, SymState.toState_getReg, tSymPre2.res, RegFile.get, E.eval, BinOp.eval, hs3_x3, sh7, mT, mRL,
      h15, hrl_sh]
    exact carriedCarry_regs l (inMerkle_merkleNodeOf sib)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [u, SymState.toState_getMem, tSymPre2.res, memEval, Addr.eval, E.eval, ↓reduceIte, hs3_18]
    · rw [← hch3.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch3.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch3.2.2.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch3.2.2.2.2.1]; simp [u, tSymPre2.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · simp [u, tSymPre2.res, memEval, Addr.eval, E.eval]
    · simp [u, tSymPre2.res, memEval, Addr.eval, E.eval]

def PRE_STEPS_G (l : Nat) : Nat := if l < 3 then 55052 else 57
def PRE_CYCLES_G (l : Nat) : Nat := if l < 3 then 320055 else 60

/-- Prefix of one layer (`sign_ht_loop` + `gsib` + `signCode[232..265)`) against `sibLeafG`: layers `0..2` compute
    the sibling leaf (`ht_build_one_leaf`), layer `3` reads it from `TBL` (no query). -/
theorem htPreG (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (l remPos : Nat) (cur : Node × Node)
    (hl : l < 4) (hrp : remPos < 2 ^ 37) (s : MachineState) (hpc : s.pc = 0x1340#64) (hstat : SignStatic sk msg s)
    (htbl : GcTable.TblAt s tbl)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (sibLeafG (skSeedOf sk) tbl l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1))
      (PRE_STEPS_G l)
      (fun u sibAns c =>
        c.steps ≤ PRE_STEPS_G l ∧ c.cycles ≤ PRE_CYCLES_G l ∧ u.pc = 0x1400#64 ∧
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
  set s1 := tSymPre1.res.st.toState s (tSymPre1.res.pc.eval s + (0x1340#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x137c#64 := by simp only [s1, SymState.toState_pc, tSymPre1.res, E.eval]; decide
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
  -- `call gsib` (word `231`)
  have hj2 : Steps signImage s1 1 1 ((s1.setReg .x1 0x1380#64).setPC 0x2790#64) :=
    Steps.of_jal_ra_code tcChbol 0 _ _ rfl rfl _ _ rfl (by decide) s1 (by rw [hpc1]; rfl)
  set s2 := (s1.setReg .x1 0x1380#64).setPC 0x2790#64
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hs2r : ∀ rg, rg ≠ .x1 → s2.getReg rg = s1.getReg rg := fun rg h => by
    simp only [s2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  -- `gsib`: `li t0, 3; bne s1, t0, ht_build_one_leaf`
  have hstA := symRun_reloc tSymGsA tIndepGsA tcGsA s2 rfl trivial
  set s2a := tSymGsA.res.st.toState s2 (tSymGsA.res.pc.eval s2 + (0x2790#64 - 0x1000#64))
  have hregsA : RegsPreserved [.x5] s2 s2a := SymState.regsPreserved tPresGsA s2 _
  have hmemA : ∀ a, s2a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil tMemNilGsA s2 _ a).trans (hs2m a)
  have hrA : ∀ rg, rg ≠ .x1 → rg ≠ .x5 → s2a.getReg rg = s1.getReg rg := fun rg h1 h5 => by
    rw [hregsA rg (by simp [h5]), hs2r rg h1]
  have hA1 : s2a.getReg .x1 = 0x1380#64 := by
    rw [hregsA .x1 (by decide)]; simp only [s2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  have hsp2a : s2a.getReg .x2 = SIGN_SEL_BASE := by rw [hrA .x2 (by decide) (by decide), hregs1 .x2 (by decide), hstat.sp]
  have r1A : RegsPreserved [.x1, .x5, .x6, .x9, .x18, .x19, .x20, .x21, .x22, .x26, .x27] s s2a := fun rg hrg => by
    rw [hrA rg (by intro h; apply hrg; simp [h]) (by intro h; apply hrg; simp [h])]
    exact hregs1 rg (not_mem_of_sub hrg (by decide))
  by_cases hl3 : l < 3
  · -- layers `0..2`: `bne` taken, `ht_build_one_leaf` with `ra = 0x13a0`
    have hpcA : s2a.pc = AutoLayout.SG_PC_ht_build_one_leaf := by
      simp only [s2a, SymState.toState_pc, tSymGsA.res, E.eval, CmpOp.eval, hs2r .x9 (by decide), hs1_9]
      interval_cases l <;> decide
    have hmg : htMerged l = true := by unfold htMerged; simp [hl3]
    have hideal : sibLeafG (skSeedOf sk) tbl l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1) =
        sibLeafM (skSeedOf sk) l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1) := by
      unfold sibLeafG; rw [if_pos hmg]
    rw [hideal]
    have hbol := htBuildOneLeaf_spec (skSeedOf sk) l (remPos / 2 ^ htHeight l) ((remPos % 2 ^ htHeight l) ^^^ 1)
      SIGN_SEL_BASE hl hsib_lt (by decide) (by decide) (by decide) s2a hpcA hsp2a
      ((hrA .x9 (by decide) (by decide)).trans hs1_9) ((hrA .x18 (by decide) (by decide)).trans hs1_18)
      ((hrA .x22 (by decide) (by decide)).trans hs1_22) ((hrA .x26 (by decide) (by decide)).trans hs1_26)
      ((hrA .x27 (by decide) (by decide)).trans hs1_27) ((hmemA _).trans hstat.seed.1) ((hmemA _).trans hstat.seed.2)
    have hpre := SimRun.steps_then ((hst1.trans hj2).trans hstA) hbol
    refine (SignHMsg.SimRun.then_steps_var (M := 32) hpre ?_).conseq
      (by simp only [PRE_STEPS_G, if_pos hl3, tSymPre1.res, tSymGsA.res]; omega) (fun _ _ _ h _ => h)
    rintro s3 sibAns c ⟨c', ⟨hpc3, _, h15, _, hregs3, hmem3, hst3, hcy3⟩, _, rfl⟩ _
    have hpc3' : s3.pc = 0x1380#64 := by rw [hpc3, hA1]; decide
    have hmem_s3 : MemEqOutside preMem s s3 := fun a ha => by
      rw [hmem3 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact ha (0x1000, 0x11c0) (by simp [preMem])
        · exact ha (0x1200, 0x1220) (by simp [preMem])
        · exact ha (0x2800, 0x2980) (by simp [preMem])
        · exact ha (0x2a00, 0x2a10) (by simp [preMem])
        · rw [show SIGN_SEL_BASE.toNat = SIGN_SEL_LO from rfl]; exact ha (SIGN_SEL_LO - 32, SIGN_SEL_LO) (by simp [preMem])), hmemA]
    have r13 : RegsPreserved preClob s s3 := r1A.trans hregs3 (by decide) (by decide)
    have hs3_x2 : s3.getReg .x2 = s.getReg .x2 := r13 .x2 (by decide)
    have hstat3 : SignStatic sk msg s3 := hstat.of_memEqOutside hs3_x2 hmem_s3 staticFree_preMem
    have hk3 : ∀ rg, rg ∉ ([.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] : List Reg) →
        rg ≠ .x1 → rg ≠ .x5 → s3.getReg rg = s1.getReg rg := fun rg h h1 h5 => (hregs3 rg h).trans (hrA rg h1 h5)
    have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 l := by
      rw [hk3 .x3 (by decide) (by decide) (by decide), hregs1 .x3 (by decide), hx3]
    have hs3_18 := (hk3 .x18 (by decide) (by decide) (by decide)).trans hs1_18
    have hs3_20 := (hk3 .x20 (by decide) (by decide) (by decide)).trans hs1_20
    have hch3 : BuildTree.ChildAt s3 cur.1 cur.2 := by
      have hk : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2a80 → s3.getMem a = s.getMem a := fun a h1 h2 =>
        hmem_s3 a (fun r hr => by
          simp only [preMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> (simp only [SIGN_SEL_LO]; omega))
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hch
      exact ⟨(hk _ (by decide) (by decide)).trans c0, (hk _ (by decide) (by decide)).trans c1,
        (hk _ (by decide) (by decide)).trans c2, (hk _ (by decide) (by decide)).trans c3,
        (hk _ (by decide) (by decide)).trans c4, (hk _ (by decide) (by decide)).trans c5⟩
    obtain ⟨u, hstT, hpcU, hregsT, hmemT, hu8, hu9, hu22, htailU⟩ :=
      htPreTail sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) cur sibAns.1 hl s3 hpc3' hstat3
        hs3_x3 hs3_18 hs3_20 h15 hch3
    refine ⟨32, 35, u, le_rfl, hstT, ?_, ?_, hpcU, r13.trans hregsT (fun _ h => h) (by decide), ?_, hu8, hu9,
      (hregsT .x18 (by decide)).trans hs3_18,
      (hregsT .x19 (by decide)).trans ((hk3 .x19 (by decide) (by decide) (by decide)).trans hs1_19),
      (hregsT .x20 (by decide)).trans hs3_20,
      (hregsT .x21 (by decide)).trans ((hk3 .x21 (by decide) (by decide) (by decide)).trans hs1_21),
      hu22,
      (hregsT .x26 (by decide)).trans ((hk3 .x26 (by decide) (by decide) (by decide)).trans hs1_26),
      (hregsT .x27 (by decide)).trans ((hk3 .x27 (by decide) (by decide) (by decide)).trans hs1_27), htailU⟩
    · simp only [ExecCost.add, PRE_STEPS_G, if_pos hl3, tSymPre1.res, tSymGsA.res]; omega
    · simp only [ExecCost.add, PRE_CYCLES_G, if_pos hl3, tSymPre1.res, tSymGsA.res]; omega
    · intro a ha
      rw [hmemT a (fun r hr => by
            simp at hr; subst hr
            rcases ha (0x1000, 0x11c0) (by simp [preMem]) with h | h <;> [left; right] <;> omega),
          hmem_s3 a ha]
  · -- layer `3`: `bne` not taken, `a4..a6 ← TBL[512 + s6]`, `ret`
    have hl3' : l = 3 := by omega
    subst hl3'
    have hpcA : s2a.pc = 0x2798#64 := by
      simp only [s2a, SymState.toState_pc, tSymGsA.res, E.eval, CmpOp.eval, hs2r .x9 (by decide), hs1_9]; decide
    have hsibT : (remPos % 2 ^ htHeight 3) ^^^ 1 < 2 ^ (9 - 0) := by
      have : remPos % 2 ^ htHeight 3 < 2 ^ 9 := hleaf_lt
      exact xor_one_lt_pow this (by decide)
    have hA22 : s2a.getReg .x22 = BitVec.ofNat 64 ((remPos % 2 ^ htHeight 3) ^^^ 1) :=
      (hrA .x22 (by decide) (by decide)).trans hs1_22
    have hobB : tSymGsB.res.obligs s2a := by
      simp only [Result.obligs, tSymGsB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hA22,
        gsib_addr _ 147472 16 rfl, gsib_addr _ 147464 8 rfl, gsib_addr _ 147456 0 rfl]
      have hP0 := two_pow_9sub_le 0
      refine ⟨?_, ?_, ?_⟩
      · apply accessValid_of_nat <;> rw [tblW_toNat 0 _ 16 hsibT (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega
      · apply accessValid_of_nat <;> rw [tblW_toNat 0 _ 8 hsibT (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega
      · apply accessValid_of_nat <;> rw [tblW_toNat 0 _ 0 hsibT (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega
    have hstB := symRun_reloc tSymGsB tIndepGsB tcGsB s2a hpcA hobB
    set s2b := tSymGsB.res.st.toState s2a (tSymGsB.res.pc.eval s2a + (0x2798#64 - 0x1000#64))
    have hpcB : s2b.pc = 0x27b0#64 := by simp only [s2b, SymState.toState_pc, tSymGsB.res, E.eval]; decide
    have hregsB : RegsPreserved [.x5, .x6, .x14, .x15, .x16] s2a s2b := SymState.regsPreserved tPresGsB s2a _
    have hmemB : ∀ a, s2b.getMem a = s2a.getMem a := SymState.memEq_of_nil tMemNilGsB s2a _
    have hstR := Steps.of_ret tcGsRet 0 rfl s2b (by rw [hpcB]; rfl)
    set s3 := s2b.setPC (s2b.getReg .x1 &&& ~~~1#64)
    have hpc3 : s3.pc = 0x1380#64 := by
      show s2b.getReg .x1 &&& ~~~1#64 = _; rw [hregsB .x1 (by decide), hA1]; decide
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
      simp only [s3, MachineState.getMem_setPC]; rw [hmemB, hmemA]
    have hr3 : ∀ rg, rg ∉ ([.x1, .x5, .x6, .x14, .x15, .x16] : List Reg) → s3.getReg rg = s1.getReg rg := fun rg h => by
      simp only [s3, MachineState.getReg_setPC]
      rw [hregsB rg (not_mem_of_sub h (by decide))]
      exact hrA rg (by intro h'; apply h; simp [h']) (by intro h'; apply h; simp [h'])
    have h15 : s3.getReg .x15 = nodeLo1 (merkleNodeOf (tbl 0 ((remPos % 2 ^ htHeight 3) ^^^ 1))) := by
      simp only [s3, MachineState.getReg_setPC, s2b, SymState.toState_getReg, tSymGsB.res, RegFile.get, E.eval,
        BinOp.eval, hA22, gsib_addr _ 147464 8 rfl]
      rw [hmemA]; exact (htbl 0 _ (by decide) hsibT).2.1
    have hstat3 : SignStatic sk msg s3 :=
      hstat.of_memEqOutside (ranges := []) (by rw [hr3 .x2 (by decide), hregs1 .x2 (by decide)])
        (fun a _ => hmem3 a) (by simp)
    have hch3 : BuildTree.ChildAt s3 cur.1 cur.2 := BuildTree.ChildAt.of_eq hch hmem3
    have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 3 := by rw [hr3 .x3 (by decide), hregs1 .x3 (by decide), hx3]
    have hs3_18 := (hr3 .x18 (by decide)).trans hs1_18
    have hs3_20 := (hr3 .x20 (by decide)).trans hs1_20
    obtain ⟨u, hstT, hpcU, hregsT, hmemT, hu8, hu9, hu22, htailU⟩ :=
      htPreTail sk msg 3 (remPos / 2 ^ htHeight 3) (remPos % 2 ^ htHeight 3) cur
        (tbl 0 ((remPos % 2 ^ htHeight 3) ^^^ 1)) (by decide) s3 hpc3 hstat3 hs3_x3 hs3_18 hs3_20 h15 hch3
    have hideal : sibLeafG (skSeedOf sk) tbl 3 (remPos / 2 ^ htHeight 3) ((remPos % 2 ^ htHeight 3) ^^^ 1) =
        pure (tbl 0 ((remPos % 2 ^ htHeight 3) ^^^ 1), []) := by
      unfold sibLeafG; rw [if_neg (by decide)]
    rw [hideal]
    have hall : Steps signImage s 57 60 u :=
      Steps.of_eq ((((((hst1.trans hj2).trans hstA).trans hstB).trans hstR).trans hstT)) rfl rfl
    refine (SimRun.of_steps_val (tbl 0 ((remPos % 2 ^ htHeight 3) ^^^ 1), ([] : List Node)) hall).conseq
      (by simp [PRE_STEPS_G]) ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    have r13 : RegsPreserved preClob s s3 := fun rg hrg => by
      rw [hr3 rg (not_mem_of_sub hrg (by decide))]
      exact hregs1 rg (not_mem_of_sub hrg (by decide))
    refine ⟨by simp [PRE_STEPS_G], by simp [PRE_CYCLES_G], hpcU, r13.trans hregsT (fun _ h => h) (by decide), ?_, hu8, hu9,
      (hregsT .x18 (by decide)).trans hs3_18,
      (hregsT .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans hs1_19),
      (hregsT .x20 (by decide)).trans hs3_20,
      (hregsT .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans hs1_21),
      hu22,
      (hregsT .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans hs1_26),
      (hregsT .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans hs1_27), htailU⟩
    intro a ha
    rw [hmemT a (fun r hr => by
          simp at hr; subst hr
          rcases ha (0x1000, 0x11c0) (by simp [preMem]) with h | h <;> [left; right] <;> omega),
        hmem3 a]

/-- The `CTRS` cells written by `sign_hwots_ok` (`CTRS[1 + l]` and `CTRS[6]`). -/
def okMem (l : Nat) : List (Nat × Nat) := [(0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388)]

theorem ctrs48_ne (l : Nat) (hl : l < 4) : (4992#64 : Word) ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

theorem hwOk (sk : SecretKey) (msg : Message) (l ctr sI : Nat) (hl : l < 4) (hctr : ctr < HT_RES_SPACE)
    (s : MachineState) (hpc : s.pc = 0x143c#64) (hstat : SignStatic sk msg s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 sI) :
    ∃ u, Steps signImage s 18 (14 + tSymStore.res.cycles) u ∧ u.pc = 0x27b4#64 ∧
      u.getReg .x1 = 0x1474#64 ∧ u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
      u.getReg .x9 = BitVec.ofNat 64 l ∧ u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l) ∧
      RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s u ∧ MemEqOutside (okMem l) s u ∧
      u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      u.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) := by
  have hobl1 : tSymOk1.res.obligs s := by
    simp only [Result.obligs, tSymOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst1 := symRun_reloc tSymOk1 tIndepOk1 tcOk1 s hpc hobl1
  set s1a := tSymOk1.res.st.toState s (tSymOk1.res.pc.eval s + (0x143c#64 - 0x1000#64))
  have hpc1a : s1a.pc = 0x1454#64 := by simp only [s1a, SymState.toState_pc, tSymOk1.res, E.eval]; decide
  have hregs1a : RegsPreserved [.x5, .x6] s s1a := SymState.regsPreserved tPresOk1 s _
  have haddr : ((s.getReg .x3 + 1#64) <<< 3 + 4944#64) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    rw [hx3]; exact ctrs_addr l hl
  have hs1a_x5 : s1a.getReg .x5 = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    simp only [s1a, SymState.toState_getReg, tSymOk1.res, RegFile.get, E.eval, BinOp.eval, sh3]
    exact haddr
  have hs1a_x8 : s1a.getReg .x8 = BitVec.ofNat 64 ctr := (hregs1a .x8 (by decide)).trans hx8
  have hstJ := symRun_reloc tSymOkJ tIndepOkJ tcOkJ s1a hpc1a trivial
  set s1b := tSymOkJ.res.st.toState s1a (tSymOkJ.res.pc.eval s1a + (0x1454#64 - 0x1000#64))
  have hpc1b : s1b.pc = 0x29d8#64 := by simp only [s1b, SymState.toState_pc, tSymOkJ.res, E.eval]; decide
  have hregs1b : RegsPreserved [] s1a s1b := SymState.regsPreserved tPresOkJ s1a _
  have hmem1b : ∀ a, s1b.getMem a = s1a.getMem a := SymState.memEq_of_nil tMemNilOkJ s1a _
  have hs1b_x5 : s1b.getReg .x5 = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := (hregs1b .x5 (by simp)).trans hs1a_x5
  have hs1b_x8 : s1b.getReg .x8 = BitVec.ofNat 64 ctr := (hregs1b .x8 (by simp)).trans hs1a_x8
  have hoblS : tSymStore.res.obligs s1b := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1b_x5]; decide)
  have hstS := symRun_reloc tSymStore tIndepStore tcStore s1b hpc1b hoblS
  set s1 := tSymStore.res.st.toState s1b (tSymStore.res.pc.eval s1b + (0x29d8#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1458#64 := by simp only [s1, SymState.toState_pc, tSymStore.res, E.eval]; decide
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
    rcases hr with rfl | rfl <;> (simp only [StaticFree, SIGN_SEL_LO]; omega)
  have hstat1 : SignStatic sk msg s1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1 hsf
  have hx3' : s1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  obtain ⟨_, _, _, _, mOB, mAB, _, _⟩ := htp_mem s1 l hl hstat1.ht
  have hobl2 : tSymOk2.res.obligs s1 := by
    simp only [Result.obligs, tSymOk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3', sh7]
    exact ⟨htp_valid l 104 hl (by omega) (by omega), htp_valid l 72 hl (by omega) (by omega)⟩
  have hst2 := symRun_reloc tSymOk2 tIndepOk2 tcOk2 s1 hpc1 hobl2
  set s2 := tSymOk2.res.st.toState s1 (tSymOk2.res.pc.eval s1 + (0x1458#64 - 0x1000#64))
  have hpc2 : s2.pc = 0x1470#64 := by simp only [s2, SymState.toState_pc, tSymOk2.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s1 s2 := SymState.regsPreserved tPresOk2 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilOk2 s1 _
  have hj : Steps signImage s2 1 1 ((s2.setReg .x1 0x1474#64).setPC 0x27b4#64) :=
    Steps.of_jal_ra_code tcCbt 0 _ _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2]; rfl)
  set u := (s2.setReg .x1 0x1474#64).setPC 0x27b4#64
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
theorem htTail (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = 0x1474#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if l + 1 < 4 then 0x1340#64 else 0x1484#64) ∧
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
   (SIGN_SEL_LO - 48, SIGN_SEL_LO), narrRng (8 + l) (8 + l), narrRng (13 + htOthBase l) (13 + htOthBase l + htL l - 2),
   narrRng (141 + htAuthBase l) (141 + htAuthBase l + htHeight l - 1)]

/-- Footprint of one whole layer. -/
def layerMem (l : Nat) : List (Nat × Nat) := hwMem ++ (0x1008, 0x1040) :: okMem l ++ treeMem l

theorem treeMem_gap (l a : Nat) (h1 : 0x1220 ≤ a) (h2 : a < 0x1600) :
    ∀ r ∈ treeMem l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  simp only [treeMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SIGN_SEL_LO]; omega)

theorem hbtFrame_memEq {l leaf sI : Nat} (hl : l < 4) (hsI : sI < htL l) {u t : MachineState}
    (hsp : u.getReg .x2 = SIGN_SEL_BASE)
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
    · rw [show SIGN_SEL_BASE.toNat = SIGN_SEL_LO from rfl]; exact ha _ (by simp [treeMem])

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
  rcases hr with rfl | rfl <;> (simp only [StaticFree, SIGN_SEL_LO]; omega)

theorem digits_toNat (i : Nat) (hi : i < 24) : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
  simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
/-! ### 7b. Gate carry: the layer-`3` tree (`gtree`: auth copy from `TBL`, then `leafSkipM` via `gl3`) -/

/-- The `gcp` auth-copy loop (`signCode[1780..1801)`, `21` steps per node): for `i = k .. 8`,
    `NARR[ab + i] ← TBL` node `(i, (leaf >> i) ^^^ 1)`; exits to `jal gl3` (word `1801`). -/
theorem gcpLoop (tbl : Nat → Nat → BitVec 256) (leaf ab : Nat) (hleaf : leaf < 512) (hab : ab + 9 ≤ N_NARR) :
    ∀ n k (s : MachineState), k + n = 9 → 1 ≤ n → s.pc = 0x27c4#64 →
      s.getReg .x7 = BitVec.ofNat 64 k → s.getReg .x28 = BitVec.ofNat 64 (leaf / 2 ^ k) →
      s.getReg .x8 = BitVec.ofNat 64 ab → GcTable.TblAt s tbl →
      ∃ t, Steps signImage s (21 * n) (21 * n) t ∧ t.pc = 0x2818#64 ∧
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
    set s1 := tSymGcp.res.st.toState s (tSymGcp.res.pc.eval s + (0x27c4#64 - 0x1000#64)) with hs1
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
    have hpc1 : s1.pc = if k + 1 < 9 then 0x27c4#64 else 0x2818#64 := by
      simp only [s1, SymState.toState_pc, tSymGcp.res, E.eval, CmpOp.eval, BinOp.eval, hx7, hslt]
      by_cases hlt : k + 1 < 9 <;> simp only [hlt, decide_eq_true_eq, ↓reduceIte] <;> decide
    cases n with
    | zero =>
      have hk8 : k + 1 = 9 := by omega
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

/-- The write footprint of the layer-`3` target leaf (`hbtLeafSkip_spec` at `sp = SIGN_SEL_BASE`) lies in `treeMem 3`. -/
theorem leafSkipFrame_memEq {sI : Nat} (hsI : sI < htL 3) {s t : MachineState}
    (hhi : BuildTree.HighMemEqOutside (BuildTree.hbtLeafFineMem SIGN_SEL_BASE) s t)
    (hn : BuildTree.NarrEqExcept (fun j => ∃ ci < htL 3, j = chainIdxNat 3 (13 + htOthBase 3) sI ci) s t) :
    MemEqOutside (treeMem 3) s t := by
  intro a ha
  have h1 := ha (narrRng (8 + 3) (8 + 3)) (by simp [treeMem])
  have h2 := ha (narrRng (13 + htOthBase 3) (13 + htOthBase 3 + htL 3 - 2)) (by simp [treeMem])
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
    have hsel : SIGN_SEL_BASE.toNat = SIGN_SEL_LO := rfl
    rcases hrng with rfl | rfl | rfl | rfl | rfl
    · have := ha (0x1000, 0x11c0) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (0x1200, 0x1220) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (0x2800, 0x2980) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (0x2a00, 0x2a80) (by simp [treeMem]); dsimp only at this ⊢; omega
    · have := ha (SIGN_SEL_LO - 48, SIGN_SEL_LO) (by simp [treeMem]); dsimp only at this ⊢; rw [hsel]; omega

/-! ### 8. The layer tree call (`gtree`) -/

/-- Layer-`3` tree bound: `gtree` head `4` + `gcp` `189` + `jal` `1` + `gl3` `10` + `leafSkipM` (`≤ 55000` steps /
    `314000` cycles) + climb `2` + `hbt_tree_done` `1` + epilogue `7` + trailer `2`. -/
def L3_TREE_STEPS : Nat := 55217
def L3_TREE_CYCLES : Nat := 314217

def TREE_STEPS_G (l : Nat) : Nat := if l < 3 then 2 + SignBuildTree.htBuildTreeMaxSteps (htHeight l) else L3_TREE_STEPS
def TREE_CYCLES_G (l : Nat) : Nat :=
  if l < 3 then 2 + SignBuildTree.htBuildTreeMaxCycles (htHeight l) else L3_TREE_CYCLES

/-- What the layer tree call leaves behind (at word `297`). Against the pre-gate-carry `ht_build_tree` call, layer `3`
    returns through the trailer, so `ra` is clobbered as well. -/
def TreeCoreG (l sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node) : Prop :=
  t.pc = 0x1474#64 ∧ (l < 3 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  (∀ ci < htL l, NarrAt t (chainIdxNat l (13 + htOthBase l) sI ci) (r.2.2.getD ci 0)) ∧
  (∀ h < htHeight l, NarrAt t (141 + htAuthBase l + h) (r.2.1.getD h 0) ∧ InMerkle (r.2.1.getD h 0)) ∧
  RegsPreserved (.x1 :: BuildTree.htBuildTreeClob) u t ∧ MemEqOutside (treeMem l) u t

/-- Postcondition of the layer tree call. -/
def TreePostG (l _leaf sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node)
    (c : ExecCost) : Prop :=
  TreeCoreG l sI u t r ∧ c.steps ≤ TREE_STEPS_G l ∧ c.cycles ≤ TREE_CYCLES_G l

/-- Layer-`3` `gtree` up to `jal gl3` (`195` steps): head (`bne` not taken), `t2 = 0`, `t3 = leaf`, and `gcp` (the
    auth path into `NARR[172..180]`), then the leaf argument and a call to the shared entry. -/
theorem gtree3_preA (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (leaf : Nat)
    (hleaf512 : leaf < 512) (u : MachineState) (hpc : u.pc = 0x27b4#64) (htbl : GcTable.TblAt u tbl)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase 3)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 3)
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) :
    ∃ u4, Steps signImage u 195 195 u4 ∧ u4.pc = 0x2968#64 ∧ u4.getReg .x1 = 0x2820#64 ∧
      u4.getReg .x17 = u4.getReg .x20 ∧
      (∀ rg, rg ∉ ([.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28] : List Reg) → u4.getReg rg = u.getReg rg) ∧
      (∀ a : Word, (a.toNat < 0x3000 + 32 * 172 ∨ 0x3000 + 32 * 180 + 24 ≤ a.toNat) → u4.getMem a = u.getMem a) ∧
      (∀ h < 9, NarrAt u4 (172 + h) (merkleNodeOf (tbl h ((leaf / 2 ^ h) ^^^ 1)))) := by
  have hstA := symRun_reloc tSymGtA tIndepGtA tcGtA u hpc trivial
  set u1 := tSymGtA.res.st.toState u (tSymGtA.res.pc.eval u + (0x27b4#64 - 0x1000#64)) with hu1
  have hpc1 : u1.pc = 0x27bc#64 := by
    simp only [u1, SymState.toState_pc, tSymGtA.res, E.eval, CmpOp.eval, hx9]; decide
  have hregs1 : RegsPreserved [.x5] u u1 := SymState.regsPreserved tPresGtA u _
  have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilGtA u _
  have hstB := symRun_reloc tSymGtB tIndepGtB tcGtB u1 hpc1 trivial
  set u2 := tSymGtB.res.st.toState u1 (tSymGtB.res.pc.eval u1 + (0x27bc#64 - 0x1000#64)) with hu2
  have hpc2 : u2.pc = 0x27c4#64 := by simp only [u2, SymState.toState_pc, tSymGtB.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x7, .x28] u1 u2 := SymState.regsPreserved tPresGtB u1 _
  have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil tMemNilGtB u1 _
  have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 0 := by simp [u2, tSymGtB.res, RegFile.get, E.eval]
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 (leaf / 2 ^ 0) := by
    simp only [u2, SymState.toState_getReg, tSymGtB.res, RegFile.get, E.eval]
    rw [hregs1 .x20 (by decide), hx20, pow_zero, Nat.div_one]
  have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 172 := by
    rw [hregs2 .x8 (by decide), hregs1 .x8 (by decide), hx8]; rfl
  have htbl2 : GcTable.TblAt u2 tbl :=
    tblAt_of_memEq (ranges := []) htbl (fun a _ => (hmem2 a).trans (hmem1 a)) (by simp)
  obtain ⟨u3, hstC, hpc3, hregs3, hmem3, hnarr3⟩ :=
    gcpLoop tbl leaf 172 hleaf512 (by decide) 9 0 u2 rfl (by omega) hpc2 hu2_7 hu2_28 hu2_8 htbl2
  have hstArg := symRun_reloc tSymGarg tIndepGarg tcGarg u3 hpc3 trivial
  set u3a := tSymGarg.res.st.toState u3 (tSymGarg.res.pc.eval u3 + (0x2818#64 - 0x1000#64))
  have hpc3a : u3a.pc = 0x281c#64 := by simp only [u3a, SymState.toState_pc, tSymGarg.res, E.eval]; decide
  have hargR : RegsPreserved [.x17] u3 u3a := SymState.regsPreserved tPresGarg u3 _
  have hargM : ∀ a, u3a.getMem a = u3.getMem a := SymState.memEq_of_nil tMemNilGarg u3 _
  have hx17a : u3a.getReg .x17 = u3.getReg .x20 := by
    simp only [u3a, SymState.toState_getReg, tSymGarg.res, RegFile.get, E.eval]
  have hstD : Steps signImage u3a 1 1 ((u3a.setReg .x1 0x2820#64).setPC 0x2968#64) :=
    Steps.of_jal_ra_code tcGcall 0 _ _ rfl rfl _ _ rfl (by decide) u3a (by rw [hpc3a]; rfl)
  set u4 := (u3a.setReg .x1 0x2820#64).setPC 0x2968#64
  have hu4m : ∀ a, u4.getMem a = u3.getMem a := fun a => by
    simp only [u4, MachineState.getMem_setPC, MachineState.getMem_setReg, hargM]
  have hu4r : ∀ rg, rg ≠ .x1 → u4.getReg rg = u3a.getReg rg := fun rg h => by
    simp only [u4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  refine ⟨u4, Steps.of_eq ((((hstA.trans hstB).trans hstC).trans hstArg).trans hstD) rfl rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · rw [hu4r .x17 (by decide), hu4r .x20 (by decide), hx17a, hargR .x20 (by decide)]
  · intro rg hrg
    rw [hu4r rg (by intro h; apply hrg; simp [h]), hargR rg (not_mem_of_sub hrg (by decide)),
      hregs3 rg (not_mem_of_sub hrg (by decide)), hregs2 rg (not_mem_of_sub hrg (by decide)),
      hregs1 rg (not_mem_of_sub hrg (by decide))]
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
theorem gtree3_preB (s : MachineState) (hpc : s.pc = 0x2968#64) (hx2 : s.getReg .x2 = SIGN_SEL_BASE)
    (hleaf : s.getReg .x17 = s.getReg .x20) :
    ∃ t, Steps signImage s 10 10 t ∧
      t.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x2 = SIGN_SEL_BASE - 48#64 ∧ t.getReg .x17 = 1#64 ∧ t.getReg .x19 = 0#64 ∧
      t.getReg .x22 = s.getReg .x20 ∧ RegsPreserved [.x2, .x17, .x19, .x22] s t ∧
      t.getMem (SIGN_SEL_BASE - 48#64) = s.getReg .x1 ∧ t.getMem (SIGN_SEL_BASE - 48#64 + 8#64) = s.getReg .x22 ∧
      t.getMem (SIGN_SEL_BASE - 48#64 + 16#64) = s.getReg .x23 ∧
      t.getMem (SIGN_SEL_BASE - 48#64 + 24#64) = s.getReg .x24 ∧
      t.getMem (SIGN_SEL_BASE - 48#64 + 32#64) = s.getReg .x25 ∧
      MemEqOutside [(SIGN_SEL_LO - 48, SIGN_SEL_LO)] s t := by
  have hobE : tSymGl3.res.obligs s := by
    simp only [Result.obligs, tSymGl3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact accessValid_of_nat _ 8 (by decide) (by decide)
  have hstE := symRun_reloc tSymGl3 tIndepGl3 tcGl3 s hpc hobE
  set t := tSymGl3.res.st.toState s (tSymGl3.res.pc.eval s + (0x2968#64 - 0x1000#64)) with ht
  have e48 : SIGN_SEL_BASE + 18446744073709551568#64 = SIGN_SEL_BASE - 48#64 := by decide
  have e40 : SIGN_SEL_BASE + 18446744073709551576#64 = SIGN_SEL_BASE - 48#64 + 8#64 := by decide
  have e32 : SIGN_SEL_BASE + 18446744073709551584#64 = SIGN_SEL_BASE - 48#64 + 16#64 := by decide
  have e24 : SIGN_SEL_BASE + 18446744073709551592#64 = SIGN_SEL_BASE - 48#64 + 24#64 := by decide
  have e16 : SIGN_SEL_BASE + 18446744073709551600#64 = SIGN_SEL_BASE - 48#64 + 32#64 := by decide
  refine ⟨t, Steps.of_eq hstE rfl rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved tPresGl3 s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [t, SymState.toState_pc, tSymGl3.res, E.eval]; decide
  · simp only [t, SymState.toState_getReg, tSymGl3.res, RegFile.get, E.eval, BinOp.eval, hx2, e48]
  · simp [t, tSymGl3.res, RegFile.get, E.eval, hleaf]
  · simp [t, tSymGl3.res, RegFile.get, E.eval, hleaf]
  · simp [t, tSymGl3.res, RegFile.get, E.eval, hleaf]
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x2968#64 - 0x1000#64)) 18446744073709551568#64 (.reg .x1) rfl
    rw [hx2, e48] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x2968#64 - 0x1000#64)) 18446744073709551576#64 (.reg .x22) rfl
    rw [hx2, e40] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x2968#64 - 0x1000#64)) 18446744073709551584#64 (.reg .x23) rfl
    rw [hx2, e32] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x2968#64 - 0x1000#64)) 18446744073709551592#64 (.reg .x24) rfl
    rw [hx2, e24] at h; exact h
  · have h := gl3_rd s (tSymGl3.res.pc.eval s + (0x2968#64 - 0x1000#64)) 18446744073709551600#64 (.reg .x25) rfl
    rw [hx2, e16] at h; exact h
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (SIGN_SEL_LO - 48, SIGN_SEL_LO) (by simp)
    simp only [tSymGl3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hx2]; intro heq; rw [heq] at h1; revert h1; decide)

/-- Layer-`3` exit after the target leaf (`12` steps): climb exit (`rel 152 → 159`), `hbt_tree_done` (height `0`),
    the epilogue (back to the saved `ra` = the trailer), and the trailer `li s3, 9; j 0x14a4`. -/
theorem gtree3_post (leaf : Nat) (hleaf : leaf < 4096) (u6 : MachineState)
    (hpc : u6.pc = AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 152))
    (hx2 : u6.getReg .x2 = SIGN_SEL_BASE - 48#64) (hx19 : u6.getReg .x19 = 0#64)
    (hx20 : u6.getReg .x20 = BitVec.ofNat 64 leaf) (hx24 : u6.getReg .x24 = 0#64)
    (hra : u6.getMem (SIGN_SEL_BASE - 48#64) = 0x2820#64) :
    ∃ u10, Steps signImage u6 12 12 u10 ∧ u10.pc = 0x1474#64 ∧ u10.getReg .x19 = 9#64 ∧
      u10.getReg .x2 = SIGN_SEL_BASE ∧
      u10.getReg .x22 = u6.getMem (SIGN_SEL_BASE - 48#64 + 8#64) ∧ u10.getReg .x23 = u6.getMem (SIGN_SEL_BASE - 48#64 + 16#64) ∧
      u10.getReg .x24 = u6.getMem (SIGN_SEL_BASE - 48#64 + 24#64) ∧ u10.getReg .x25 = u6.getMem (SIGN_SEL_BASE - 48#64 + 32#64) ∧
      RegsPreserved [.x1, .x2, .x19, .x22, .x23, .x24, .x25] u6 u10 ∧ (∀ a, u10.getMem a = u6.getMem a) := by
  obtain ⟨u7, hstG, hpc7, hregs7, hmem7⟩ := hbtClimbExit0 BuildTree.htBuildTreeLayout_sign leaf hleaf u6
    hpc hx19 hx20 hx24
  obtain ⟨u8, hstH, hpc8, hregs8, hmem8⟩ := BuildTree.hbtTreeDone_spec BuildTree.htBuildTreeLayout_sign 0 u7 hpc7
    (by rw [hregs7 .x19 (by simp), hx19]) (by rw [hregs7 .x24 (by simp), hx24])
  have hm68 : ∀ a, u8.getMem a = u6.getMem a := fun a => by rw [hmem8, hmem7]
  obtain ⟨u9, hstI, hpc9, hu9_1, hu9_2, hu9_22, hu9_23, hu9_24, hu9_25, hregs9, hmem9⟩ :=
    BuildTree.hbtEpilogue_spec BuildTree.htBuildTreeLayout_sign SIGN_SEL_BASE (by decide) (by decide) (by decide)
      u8 hpc8 (by rw [hregs8 .x2 (by simp), hregs7 .x2 (by simp), hx2])
  have hpc9' : u9.pc = 0x2820#64 := by rw [hpc9, hm68, hra]; decide
  have hstJ := symRun_reloc tSymTrl tIndepTrl tcTrl u9 hpc9' trivial
  set u10 := tSymTrl.res.st.toState u9 (tSymTrl.res.pc.eval u9 + (0x2820#64 - 0x1000#64)) with hu10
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

/-- **Layer `3` (gate carry).** From `gtree` (`pc = 0x2bc0`, `s1 = 3`) with the top table in `TBL`: the auth path
    `topAuthOf tbl leaf` is copied into `NARR[AB..AB + 8]` (no query), the target leaf runs `leafSkipM` (its revealed
    chain nodes into `NARR`), and the trailer returns to word `297` with `s3 = 9`. Simulates `htLayerSignG … 3`. -/
theorem gtree3 (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (tree leaf sI : Nat)
    (v : WotsDigits) (hleaf : leaf < 2 ^ htHeight 3) (hpres : leaf < htN 3) (hsI : sI = step1Idx 3 v)
    (hv : wotsValid 3 v) (u : MachineState) (hpc : u.pc = 0x27b4#64) (hstat : SignStatic sk msg u)
    (htbl : GcTable.TblAt u tbl)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase 3)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 3)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight 3))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase 3))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL 3)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW 3 - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL 3, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (htLayerSignG (skSeedOf sk) tbl 3 tree leaf (htVf v)) (TREE_STEPS_G 3)
      (fun t r c => TreePostG 3 leaf sI u t r c) := by
  have hsp : u.getReg .x2 = SIGN_SEL_BASE := hstat.sp
  have hleaf512 : leaf < 512 := hleaf
  have hsI' : sI < htL 3 := hsI ▸ step1Idx_lt 3 v
  obtain ⟨u4, hstA4, hpc4, hu4_1, hu4_leaf, hr_u4, hm_u4, hnarr4⟩ :=
    gtree3_preA sk msg tbl leaf hleaf512 u hpc htbl hx8 hx9 hx20
  have hu4_2 : u4.getReg .x2 = SIGN_SEL_BASE := by rw [hr_u4 .x2 (by decide), hsp]
  obtain ⟨u5, hst45, hpc5, hu5_2, hu5_17, hu5_19, hu5_22', hregs5, hf0', hf8', hf16', hf24', hf32', hmE⟩ :=
    gtree3_preB u4 hpc4 hu4_2 hu4_leaf
  have hstAE : Steps signImage u 205 205 u5 := Steps.of_eq (hstA4.trans hst45) rfl rfl
  have hu5_22 : u5.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hu5_22', hr_u4 .x20 (by decide), hx20]
  have hr_u5 : ∀ rg, rg ∉ ([.x1, .x2, .x5, .x6, .x7, .x14, .x15, .x16, .x17, .x19, .x22, .x28] : List Reg) →
      u5.getReg rg = u.getReg rg := fun rg hrg => by
    rw [hregs5 rg (not_mem_of_sub hrg (by decide)), hr_u4 rg (not_mem_of_sub hrg (by decide))]
  have hf0 : u5.getMem (SIGN_SEL_BASE - 48#64) = 0x2820#64 := hf0'.trans hu4_1
  have hf8 : u5.getMem (SIGN_SEL_BASE - 48#64 + 8#64) = u.getReg .x22 := hf8'.trans (hr_u4 .x22 (by decide))
  have hf16 : u5.getMem (SIGN_SEL_BASE - 48#64 + 16#64) = u.getReg .x23 := hf16'.trans (hr_u4 .x23 (by decide))
  have hf24 : u5.getMem (SIGN_SEL_BASE - 48#64 + 24#64) = u.getReg .x24 := hf24'.trans (hr_u4 .x24 (by decide))
  have hf32 : u5.getMem (SIGN_SEL_BASE - 48#64 + 32#64) = u.getReg .x25 := hf32'.trans (hr_u4 .x25 (by decide))
  have hm_u_u5 : ∀ a : Word, (a.toNat < 0x3000 + 32 * 172 ∨ 0x3000 + 32 * 180 + 24 ≤ a.toNat) →
      (a.toNat < SIGN_SEL_LO - 48 ∨ SIGN_SEL_LO ≤ a.toNat) → u5.getMem a = u.getMem a := fun a h1 h2 => by
    rw [hmE a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact h2),
      hm_u4 a h1]
  have hhiR : ∀ r ∈ ([(SIGN_SEL_LO - 48, SIGN_SEL_LO)] : List (Nat × Nat)), 0x46c0 ≤ r.1 := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; unfold SIGN_SEL_LO; omega
  have hnarr5 : ∀ h < 9, NarrAt u5 (172 + h) (merkleNodeOf (tbl h ((leaf / 2 ^ h) ^^^ 1))) := fun h hh => by
    have hj : 172 + h < N_NARR := by unfold N_NARR; omega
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
    rw [getByte_of_getMem (hm_u_u5 _ (by left; omega) (by left; unfold SIGN_SEL_LO; omega)), hdig ci hci]; rfl
  have hcfg : (∀ ci < htL 3, chainIdxNat 3 (13 + htOthBase 3) sI ci < N_NARR) ∧
      (∀ a b, a < htL 3 → b < htL 3 →
        chainIdxNat 3 (13 + htOthBase 3) sI a = chainIdxNat 3 (13 + htOthBase 3) sI b → a = b) ∧
      (∀ ci < htL 3, ∀ h < 9, chainIdxNat 3 (13 + htOthBase 3) sI ci ≠ 172 + h) := by
    have hs := hsI'
    simp only [htL, htOthBase, N_NARR] at hs ⊢
    refine ⟨fun ci hci => ?_, fun a b ha hb h => ?_, fun ci hci h hh => ?_⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · unfold chainIdxNat at h; split_ifs at h <;> omega
    · unfold chainIdxNat; split_ifs <;> omega
  obtain ⟨hcLt, hcInj, hcDisj⟩ := hcfg
  have hleafS := BuildTree.hbtLeafSkip_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) 3 tree leaf
    (13 + htOthBase 3) sI (htVf v) SIGN_SEL_BASE (by decide) rfl (by omega) hpres (by decide) (by decide) (by decide)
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
    have hfr6 : ∀ a : Word, a.toNat + 8 ≤ SIGN_SEL_LO - 8 → SIGN_SEL_LO - 48 ≤ a.toNat → u6.getMem a = u5.getMem a := by
      intro a h1 h2
      apply hhigh6 a (by unfold SIGN_SEL_LO at h1 h2; omega)
      intro rng hrng
      simp only [BuildTree.hbtLeafFineMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      have hsel : SIGN_SEL_BASE.toNat = SIGN_SEL_LO := rfl
      rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; unfold SIGN_SEL_LO at *; omega)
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
      rw [show 141 + htAuthBase 3 + h = 172 + h from rfl, topAuthOf_getD' tbl leaf h hh9]
      have hj : 172 + h < N_NARR := by unfold N_NARR; omega
      exact ⟨narrAt_of_eq hmem10
        (hnarr6.narrAt hj (fun ⟨ci, hci, hci'⟩ => hcDisj ci hci h hh9 hci'.symm) (hnarr5 h hh9)),
        inMerkle_merkleNodeOf _⟩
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
      have hnotB : rg ∉ BuildTree.hbtBodyClob := SignBuildTree.hbtBodyClob_of_htBuildTreeClob rg hrg' h1 h2 h22 h23 h24 h25
      rw [hregs10 rg (by simp [h1, h2, h19, h22, h23, h24, h25]), hregs6 rg hnotB]
      apply hr_u5 rg
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h17 rfl).elim | exact (h19 rfl).elim
        | exact (h22 rfl).elim | exact (hrg' (by decide)).elim
    · -- memory: `NARR[172..180]`, the frame, the leaf scratch and chain slots
      intro a ha
      have hnar := ha (narrRng (141 + htAuthBase 3) (141 + htAuthBase 3 + htHeight 3 - 1)) (by simp [treeMem])
      have hsel := ha (SIGN_SEL_LO - 48, SIGN_SEL_LO) (by simp [treeMem])
      simp only [narrRng, htAuthBase, htHeight] at hnar
      rw [hmem10, leafSkipFrame_memEq hsI' hhigh6 hnarr6 a ha, hm_u_u5 a (by omega) hsel]
  · rintro t r c ⟨c', ⟨u6, sv, c1, c2, ⟨_, hcs1, hcc1⟩, _, ⟨rfl, rfl, hcore⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨hcore, ?_, ?_⟩
    · simp only [ExecCost.add, TREE_STEPS_G, L3_TREE_STEPS, if_neg (Nat.lt_irrefl 3)]; omega
    · simp only [ExecCost.add, TREE_CYCLES_G, L3_TREE_CYCLES, if_neg (Nat.lt_irrefl 3)]; omega

/-- The layer tree call (`gtree`, word `296`): layers `0..2` take the `bne` to `ht_build_tree` (`treeTopM`); layer `3`
    is `gtree3`. -/
theorem htTreeG (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (l tree leaf sI : Nat)
    (v : WotsDigits) (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hv : wotsValid l v) (u : MachineState) (hpc : u.pc = 0x27b4#64)
    (hstat : SignStatic sk msg u) (htbl : GcTable.TblAt u tbl) (hx1 : u.getReg .x1 = 0x1474#64)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (141 + htAuthBase l)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (13 + htOthBase l))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (htLayerSignG (skSeedOf sk) tbl l tree leaf (htVf v)) (TREE_STEPS_G l)
      (fun t r c => TreePostG l leaf sI u t r c) := by
  by_cases hm : l < 3
  · have hstA := symRun_reloc tSymGtA tIndepGtA tcGtA u hpc trivial
    set u1 := tSymGtA.res.st.toState u (tSymGtA.res.pc.eval u + (0x27b4#64 - 0x1000#64)) with hu1
    have hpc1 : u1.pc = AutoLayout.SG_PC_ht_build_tree := by
      simp only [u1, SymState.toState_pc, tSymGtA.res, E.eval, CmpOp.eval, hx9]
      interval_cases l <;> decide
    have hregs1 : RegsPreserved [.x5] u u1 := SymState.regsPreserved tPresGtA u _
    have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilGtA u _
    have hk : ∀ rg, rg ≠ .x5 → u1.getReg rg = u.getReg rg := fun rg h => hregs1 rg (by simp [h])
    obtain ⟨hh1, hh2, _, _, _, _, hob, hab, habN, _⟩ := ht_cfg l hl
    have hsp : u1.getReg .x2 = SIGN_SEL_BASE := (hk .x2 (by decide)).trans hstat.sp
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
    have hpc' : ∀ t : MachineState, t.pc = u1.getReg .x1 &&& ~~~1#64 → t.pc = 0x1474#64 := fun t ht => by
      rw [ht, hk .x1 (by decide), hx1]; decide
    have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    unfold htLayerSignG
    rw [if_pos hmg, BuildTree.treeTopM_eq_treeTopHM]
    refine (SimRun.steps_then hstA (BuildTree.htBuildTreeMerged_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) l
      tree (htHeight l) (13 + htOthBase l) (141 + htAuthBase l) sI (some leaf) (some (htVf v)) hl (by omega) hh1 hh2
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

def LAYER_STEPS (l : Nat) : Nat :=
  55073 + HW_ITER_STEPS * htMaxCtr l + SignBuildTree.htBuildTreeMaxSteps (htHeight l)
def LAYER_CYCLES (l : Nat) : Nat :=
  320300 + HW_ITER_CYCLES * htMaxCtr l +
    SignBuildTree.htBuildTreeMaxCycles (htHeight l)

/-- Registers the HT phase may change (`sp`, `s7..s9` are kept). -/
def htClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x22, .x26, .x27, .x28, .x29, .x30, .x31]

/-- What an accepted layer leaves behind (state after the loop tail). -/
def LayerOk (l remPos ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (t : MachineState) : Prop :=
  t.pc = (if l + 1 < 4 then 0x1340#64 else 0x1484#64) ∧ t.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧
  t.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧ (l + 1 < 4 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  ctr < HT_RES_SPACE ∧ t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  NarrAt t (8 + l) (r.2.2.getD (step1Idx l v) 0) ∧
  (∀ j < htL l - 1, NarrAt t (13 + htOthBase l + j) ((removeAt (step1Idx l v) r.2.2).getD j 0)) ∧
  (∀ h < htHeight l, SignSigCodec.NarrAtSign t (141 + htAuthBase l + h) ((htAuthStrip l r.2.1).getD h 0))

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
  · exact ⟨(SIGN_SEL_LO - 48, SIGN_SEL_LO), by simp [layerMem, treeMem], by simp [SIGN_SEL_LO], le_rfl⟩

def LAYER_STEPS_G (l : Nat) : Nat := PRE_STEPS_G l + (HW_ITER_STEPS * htMaxCtr l + (23 + TREE_STEPS_G l))
def LAYER_CYCLES_G (l : Nat) : Nat :=
  PRE_CYCLES_G l + (HW_ITER_CYCLES * htMaxCtr l + (19 + tSymStore.res.cycles + TREE_CYCLES_G l))

theorem layerMem_tbl (l : Nat) (hl : l < 4) : ∀ r ∈ layerMem l, r.2 ≤ 0x20000 ∨ 0x28000 ≤ r.1 := by
  interval_cases l <;> decide

theorem htLayerG (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (pos l remPos : Nat)
    (cur : Node × Node) (hl : l < 4) (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l)
    (s : MachineState) (hpc : s.pc = 0x1340#64) (hstat : SignStatic sk msg s) (htbl : GcTable.TblAt s tbl)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (htLayerMG (skSeedOf sk) tbl l remPos cur) (LAYER_STEPS_G l)
      (fun t o c => c.steps ≤ LAYER_STEPS_G l ∧ c.cycles ≤ LAYER_CYCLES_G l ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2454#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpow⟩ := ht_cfg l hl
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have hleaf : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  have hPre := htPreG sk msg tbl l remPos cur hl hrp37 s hpc hstat htbl hx3 hx4 hch
  unfold htLayerMG
  refine (SimRun.bind hPre
    (m₂ := HW_ITER_STEPS * htMaxCtr l + (23 + TREE_STEPS_G l))
    (P₂ := fun _ _ _ (t : MachineState)
      (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
      c.steps ≤ HW_ITER_STEPS * htMaxCtr l + (23 + TREE_STEPS_G l) ∧
      c.cycles ≤ HW_ITER_CYCLES * htMaxCtr l + (19 + tSymStore.res.cycles + TREE_CYCLES_G l) ∧
      RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
      match o with
      | none => t.pc = 0x2454#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun u1 sibAns c0 hP0 _ => ?_)).conseq (by unfold LAYER_STEPS_G; omega) ?_
  · obtain ⟨_, _, hpc1, hregs1, hmem1, h1x8, h1x9, h1x18, h1x19, h1x20, h1x21, h1x22, h1x26, h1x27, htail1⟩ := hP0
    have hstat1 : SignStatic sk msg u1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1 staticFree_preMem
    have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
    have h1x4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hregs1 .x4 (by decide)).trans hx4
    have hmem1L : MemEqOutside (layerMem l) s u1 := BgsOwnerBase.memEq_sub hmem1 (preMem_sub_layer l)
    have hS := hwSearch sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l)
      (auth0Carry l (merkleNodeOf sibAns.1)) cur hl (by omega) (auth0Carry_lt l _)
      (htMaxCtr l) 0 0 u1 (htMaxCtr_pos l) le_rfl (htWireRadix_pos l) (by decide)
      hpc1 hstat1 h1x3 (by simpa using h1x8) h1x9 h1x21 h1x22 htail1
    refine (SimRun.bind hS (m₂ := 23 + TREE_STEPS_G l)
      (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
        (c : ExecCost) =>
        c.steps ≤ 23 + TREE_STEPS_G l ∧
        c.cycles ≤ 19 + tSymStore.res.cycles + TREE_CYCLES_G l ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2454#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t)
      (fun t found c₁ hP _ => ?_)).conseq (by omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hmT⟩ := hP
      have hregs_sT : RegsPreserved htClob s t := hregs1.trans hregsT (by decide) (by decide)
      have hmem_sT : MemEqOutside (layerMem l) s t :=
        hmem1L.trans (memEq_layer hmemT (by intro x hx; simp [layerMem, hx]))
      have htx3 : t.getReg .x3 = BitVec.ofNat 64 l := (hregsT .x3 (by decide)).trans h1x3
      have htx4 : t.getReg .x4 = BitVec.ofNat 64 remPos := (hregsT .x4 (by decide)).trans h1x4
      rcases found with _ | ⟨ctr, v⟩
      · refine (SimRun.of_steps_val none (Steps.refl t)).conseq (by omega) ?_
        rintro u o c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregs_sT, hmem_sT, hmT, htx3, htx4⟩
      · obtain ⟨hctr, hpcT, htx8, htx11, hv, hdig⟩ := hmT
        have hstatT : SignStatic sk msg t := hstat1.of_memEqOutside (hregsT .x2 (by decide)) hmemT staticFree_hwMem
        obtain ⟨u2, hst2, hpc2, hu2x1, hu2x8, hu2x9, hu2x21, hregs2, hmem2, hu2sI, hu2ctr⟩ :=
          hwOk sk msg l ctr (step1Idx l v) hl hctr t hpcT hstatT htx3 htx8 htx11
        have hstat2 : SignStatic sk msg u2 :=
          hstatT.of_memEqOutside (hregs2 .x2 (by decide)) hmem2 (staticFree_okMem l hl)
        have hmem_s2 : MemEqOutside (layerMem l) s u2 :=
          hmem_sT.trans (memEq_layer hmem2 (by intro x hx; simp [layerMem, hx]))
        have htbl2 : GcTable.TblAt u2 tbl := tblAt_of_memEq htbl hmem_s2 (layerMem_tbl l hl)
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
        have hT := htTreeG sk msg tbl l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (step1Idx l v) v hl
          hleaf hpres rfl hv u2 hpc2 hstat2 htbl2 hu2x1 hu2x8 hu2x9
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
        · obtain ⟨⟨hpc3, hch3, hl1, hl2, hn1, hn2, hregs3, hmem3⟩, _, _⟩ := hP3
          have hx3_3 : t3.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), htx3]
          obtain ⟨t4, hst4, hpc4, hx3_4, hx4_4, hregs4, hmem4⟩ := htTail l hl t3 hpc3 hx3_3
          refine (SimRun.of_steps_val (some (ctr, v, r)) hst4).conseq le_rfl ?_
          rintro t' o' c' ⟨rfl, rfl, rfl⟩ _
          have hsI := step1Idx_lt l v
          refine ⟨rfl, rfl, ⟨hpc4, hx3_4, ?_, fun h => BuildTree.ChildAt.of_eq (hch3 (by omega)) hmem4, hctr, ?_, hl1,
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
        · rintro t4 o c ⟨c', ⟨t3, r, c3, c4, ⟨⟨_, _, _, _, _, _, hregs3, hmem3⟩, hcs3, hcc3⟩, _,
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
    refine ⟨by simp only [ExecCost.add]; unfold LAYER_STEPS_G; omega,
      by unfold LAYER_CYCLES_G; simp only [ExecCost.add, tSymStore.res] at hcc1 ⊢; omega, hregs, hmem, hm⟩

/-! ### 10. The layer loop -/

/-- Everything the HT phase may write: scratch, `DIGITS`, `CTRS[1..6]`, the `ht_build_tree` stack frame, and the
    HT `NARR` slots `8..11`, `61..140`, `144..180`. -/
def htMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1388), (0x1600, 0x1740), (0x2800, 0x2980),
   (0x2a00, 0x2a80), (SIGN_SEL_LO - 48, SIGN_SEL_LO), narrRng 8 11, narrRng 61 140, narrRng 144 180]

theorem staticFree_htMem : ∀ r ∈ htMem, StaticFree r := by
  intro r hr
  simp only [htMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [StaticFree, SIGN_SEL_LO]; omega)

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
    (simp only [SIGN_SEL_LO]; omega)

theorem layerMem_ctrs (l j : Nat) (hl : l < 4) (hj : j < 4) (hjl : j ≠ l) :
    ∀ r ∈ layerMem l, 0x1350 + 8 * (1 + j) < r.1 ∨ r.2 ≤ 0x1350 + 8 * (1 + j) := by
  intro r hr
  simp only [layerMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SIGN_SEL_LO]; omega)

/-- Loop invariant at `sign_ht_loop` (layer `l < 4`) or at `call pack_sig` (`l = 4`). -/
structure HtInv (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState) : Prop where
  pc : s.pc = if l < 4 then 0x1340#64 else 0x1484#64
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
  n3 : ∀ j < htAuthBase l - 3, SignSigCodec.NarrAtSign s (144 + j) (auths.getD j 0)
  c : ∀ j < l, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) =
      BitVec.ofNat 64 (ctrs.reverse.getD j 0 % htWireRadix j) ∧
    ctrs.reverse.getD j 0 < HT_RES_SPACE

theorem HtInv.step {sk : SecretKey} {msg : Message} {pos l remPos : Nat} {cur : Node × Node}
    {s1s oths auths : List Node} {ctrs : List Nat} {s t : MachineState} (hl : l < 4) (ctr : Nat)
    (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (hinv : HtInv sk msg pos l remPos cur s1s oths auths ctrs s) (hstat : SignStatic sk msg t)
    (hmem : MemEqOutside (layerMem l) s t) (hok : LayerOk l remPos ctr v r t) :
    HtInv sk msg pos (l + 1) (remPos / 2 ^ htHeight l) r.1 (s1s ++ [r.2.2.getD (step1Idx l v) 0])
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
      SignSigCodec.NarrAtSign s k nd → SignSigCodec.NarrAtSign t k nd := fun k nd hk h => by
    unfold SignSigCodec.NarrAtSign at h ⊢
    cases hnc : SignSigCodec.narrCarryLayer k with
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
def HtPost (sk : SecretKey) (msg : Message) (pos : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) : Prop :=
  SignStatic sk msg t ∧ MemEqOutside htMem s t ∧ RegsPreserved htClob s t ∧
  match res with
  | Sum.inl l => t.pc = AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
      t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x1484#64 ∧
      s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4 ∧
      (∀ l < 4, NarrAt t (8 + l) (s1s.getD l 0)) ∧ (∀ j < 80, NarrAt t (61 + j) (oths.getD j 0)) ∧
      (∀ j < 37, SignSigCodec.NarrAtSign t (144 + j) (auths.getD j 0)) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) =
          BitVec.ofNat 64 (ctrs.getD l 0 % htWireRadix l) ∧
        ctrs.getD l 0 < HT_RES_SPACE)

def htStepsRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_STEPS (D_LAYERS - (rem + 1)) + htStepsRem rem

def htCyclesRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_CYCLES (D_LAYERS - (rem + 1)) + htCyclesRem rem

def htStepsRemG : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_STEPS_G (D_LAYERS - (rem + 1)) + htStepsRemG rem

def htCyclesRemG : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_CYCLES_G (D_LAYERS - (rem + 1)) + htCyclesRemG rem

theorem htMem_tbl : ∀ r ∈ htMem, r.2 ≤ 0x20000 ∨ 0x28000 ≤ r.1 := by decide

theorem htLoopG (sk : SecretKey) (msg : Message) (tbl : Nat → Nat → BitVec 256) (pos : Nat) (hpos : pos < POS_LIMIT)
    (s0 : MachineState) (htbl0 : GcTable.TblAt s0 tbl) :
    ∀ (rem : Nat), rem ≤ D_LAYERS → ∀ (remPos : Nat) (cur : Node × Node) (s1s oths auths : List Node)
      (ctrs : List Nat) (s : MachineState),
      HtInv sk msg pos (D_LAYERS - rem) remPos cur s1s oths auths ctrs s →
      MemEqOutside htMem s0 s → RegsPreserved htClob s0 s →
      SimRun signImage s (signHtLoopEG (skSeedOf sk) tbl rem remPos cur s1s oths auths ctrs) (htStepsRemG rem)
        (fun t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRemG rem ∧ c.cycles ≤ htCyclesRemG rem) := by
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
    have hpc : s.pc = 0x1340#64 := by rw [hinv.pc, if_pos hl]
    have htbl : GcTable.TblAt s tbl := tblAt_of_memEq htbl0 hmem0 htMem_tbl
    have hL := htLayerG sk msg tbl pos (D_LAYERS - (rem + 1)) remPos cur hl hpos hinv.rp s hpc hinv.st htbl hinv.gp
      hinv.tp (hinv.child hl)
    refine (SimRun.bind hL (m₂ := htStepsRemG rem)
      (P₂ := fun _ _ _ t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRemG rem ∧
        c.cycles ≤ htCyclesRemG rem)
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
        exact ⟨⟨hstatT, hmem0t, hregs0t, hpcT, hl, hx3T, by rw [hx4T, hinv.rp]; rfl⟩, by simp, by simp⟩
      · have hinv' := HtInv.step hl ctr v r hinv hstatT hmemL hm
        rw [← hrem'] at hinv'
        exact ih (by omega) _ _ _ _ _ _ t hinv' hmem0t hregs0t
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hpost, hcs2, hcc2⟩, _, rfl⟩ _
      refine ⟨hpost, by simp only [ExecCost.add, htStepsRemG]; omega, by simp only [ExecCost.add, htCyclesRemG]; omega⟩

/-! ### 11. The HT phase -/

/-- `CTRS[1 + l]` in the `SignTablesAndCtrs` spelling. -/
theorem ctrs_cell (l : Nat) : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l)) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]

/-- Pre-gate-carry bounds (full layer-`3` tree and sibling leaf), kept for comparison. -/
def HT_STEPS : Nat := 1 + htStepsRem D_LAYERS
def HT_CYCLES : Nat := 1 + htCyclesRem D_LAYERS

/-- Gate-carry bounds of the HT phase (layer `3`: one `leafSkipM` leaf plus the stubs). -/
def HT_STEPS_G : Nat := 1 + htStepsRemG D_LAYERS
def HT_CYCLES_G : Nat := 1 + htCyclesRemG D_LAYERS

theorem htStepsG_le : HT_STEPS_G ≤ HT_STEPS := by decide
theorem htCyclesG_le : HT_CYCLES_G ≤ HT_CYCLES := by decide
theorem htCyclesG_le_const : HT_CYCLES_G ≤ 3800000000 := by decide
theorem htStepsG_le_const : HT_STEPS_G ≤ 3800000000 := by decide

/-- The interface postcondition is the pre-gate-carry `HtPost` verbatim. -/
theorem htPost_eq_htPostG : @HtPost = @GcHtIface.HtPostG := rfl

/-- **HT phase of `_start` (gate carry)** (`signCode[214..301)` with the `gsib` / `gtree` stubs): from `li gp, 0`
    (`pc = 0x1358`, `tp = pos`, the merged forest children `cur` in `CHILD`, the top table `tbl` in `TBL`) the machine
    lockstep-simulates `signHtLoopEG (skSeedOf sk) tbl 4 pos cur [] [] [] []`. A failing layer `l` ends at
    `memo_reject` with `gp = l`, `tp = memoIdx l pos`; success ends at `call pack_sig` (`0x14b4`) with the
    `4 + 80 + 37` HT nodes in `NARR` (`NARR[180]` the full `auth[3][8]` node) and the four HT counters in `CTRS[1..4]`. -/
theorem ht_specG (sk : SecretKey) (msg : Message) : GcHtIface.HtSpecG sk msg HT_STEPS_G HT_CYCLES_G := by
  intro pos cur tbl s hpos hpc hstat htbl htp hch
  have hst := symRun_reloc tSymLi tIndepLi tcLi s hpc trivial
  set s1 := tSymLi.res.st.toState s (tSymLi.res.pc.eval s + (0x133c#64 - 0x1000#64))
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
  · simp only [ExecCost.add, HT_CYCLES_G, e2]; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignHt
