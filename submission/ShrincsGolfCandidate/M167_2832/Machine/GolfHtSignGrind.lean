import ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers

/-!
# Compact HT Sign `auth0`, `H_wots`, Grinding Loop & Unrank Shard (`GolfHtSignGrind.lean`)

Proves for `CODE_golf_ht_sign` (`165` insns at `SG_PC_ht_sign = 0x2d04#64`):
1. `ghs_auth0_hwots0_spec` (`24..73`): layer header (incremental `s5`), `auth0` (`L3_HEAP` or
   `0x2a30` -> `ht_leaf`), `divmod_128_64` + `CARRY_REM`, `H_wots` `ctr = 0` via `0x133c`,
   and hoisting `a3..a7` before jumping to `grind_chk` (`+0x13c`).
2. `ghs_grind_chk_spec` (`74..89`): continuation of `Scheme.searchLoop` starting at `grind_chk`
   after `ctr = 0` `hQuery`, looping via `0x1370` (`ctr ≥ 1`), with tight per-iteration bounds
   `≤ 50` steps and `≤ 66 + ORACLE_QUERY_RISCV_CYCLES` cycles!
3. `ghs_grind_hit_spec` (`90..96`): stores `ADDR_CTRS[ly]`, runs `unrank_wots_mitm`, and branches
   on `ly = 3` (`+0x184`) vs `ly < 3` (`+0x190`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignGrind

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsDpMath
open ShrincsGolfCandidate.M167_2832.Machine.SgWotsUnrankProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Basic Blocks (`24..96`) -/

private def ghsHdrBlk      : List (BitVec 32) := (CODE_golf_ht_sign.drop 24).take 12
private def ghsAuthL3Blk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 36).take 3
private def ghsAuthLfArg   : List (BitVec 32) := (CODE_golf_ht_sign.drop 41).take 1
private def ghsAuthLfSt    : List (BitVec 32) := (CODE_golf_ht_sign.drop 43).take 1
private def ghsDmArgBlk    : List (BitVec 32) := (CODE_golf_ht_sign.drop 45).take 1
private def ghsPostDmBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 47).take 5
private def ghsHwotsArgBlk : List (BitVec 32) := (CODE_golf_ht_sign.drop 52).take 13
private def ghsGrindSetBlk : List (BitVec 32) := (CODE_golf_ht_sign.drop 66).take 7
private def ghsGrindLpBlk  : List (BitVec 32) := (CODE_golf_ht_sign.drop 74).take 4
private def ghsGrindChkPre : List (BitVec 32) := (CODE_golf_ht_sign.drop 79).take 1
private def ghsGrindBr1    : List (BitVec 32) := (CODE_golf_ht_sign.drop 82).take 1
private def ghsGrindBr2    : List (BitVec 32) := (CODE_golf_ht_sign.drop 83).take 3
private def ghsGrindNext   : List (BitVec 32) := (CODE_golf_ht_sign.drop 86).take 2
private def ghsGrindFail   : List (BitVec 32) := (CODE_golf_ht_sign.drop 88).take 1
private def ghsHitPreBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 90).take 4
private def ghsHitBrBlk    : List (BitVec 32) := (CODE_golf_ht_sign.drop 95).take 2

shrincs_block ghsHdrSym      := symRun {} ghsHdrBlk      0x1000#64 16
shrincs_block ghsAuthL3Sym   := symRun {} ghsAuthL3Blk   0x1000#64 6
shrincs_block ghsAuthLfArgS  := symRun {} ghsAuthLfArg   0x1000#64 4
shrincs_block ghsAuthLfStS   := symRun {} ghsAuthLfSt    0x1000#64 4
shrincs_block ghsDmArgSym    := symRun {} ghsDmArgBlk    0x1000#64 4
shrincs_block ghsPostDmSym   := symRun {} ghsPostDmBlk   0x1000#64 8
shrincs_block ghsHwotsArgSym := symRun {} ghsHwotsArgBlk 0x1000#64 16
shrincs_block ghsGrindSetSym := symRun {} ghsGrindSetBlk 0x1000#64 10
shrincs_block ghsGrindLpSym  := symRun {} ghsGrindLpBlk  0x1000#64 8
shrincs_block ghsGrindChkSym := symRun {} ghsGrindChkPre 0x1000#64 4
shrincs_block ghsGrindBr1Sym := symRun {} ghsGrindBr1    0x1000#64 4
shrincs_block ghsGrindBr2Sym := symRun {} ghsGrindBr2    0x1000#64 6
shrincs_block ghsGrindNxtSym := symRun {} ghsGrindNext   0x1000#64 5
shrincs_block ghsGrindFlSym  := symRun {} ghsGrindFail   0x1000#64 4
shrincs_block ghsHitPreSym   := symRun {} ghsHitPreBlk   0x1000#64 8
shrincs_block ghsHitBrSym    := symRun {} ghsHitBrBlk    0x1000#64 5

private theorem ghsIndepHdr      : allPcIndep ghsHdrBlk      = true := rfl
private theorem ghsIndepAuthL3   : allPcIndep ghsAuthL3Blk   = true := rfl
private theorem ghsIndepAuthLfA  : allPcIndep ghsAuthLfArg   = true := rfl
private theorem ghsIndepAuthLfS  : allPcIndep ghsAuthLfSt    = true := rfl
private theorem ghsIndepDmArg    : allPcIndep ghsDmArgBlk    = true := rfl
private theorem ghsIndepPostDm   : allPcIndep ghsPostDmBlk   = true := rfl
private theorem ghsIndepHwotsArg : allPcIndep ghsHwotsArgBlk = true := rfl
private theorem ghsIndepGrindSet : allPcIndep ghsGrindSetBlk = true := rfl
private theorem ghsIndepGrindLp  : allPcIndep ghsGrindLpBlk  = true := rfl
private theorem ghsIndepGrindChk : allPcIndep ghsGrindChkPre = true := rfl
private theorem ghsIndepGrindBr1 : allPcIndep ghsGrindBr1    = true := rfl
private theorem ghsIndepGrindBr2 : allPcIndep ghsGrindBr2    = true := rfl
private theorem ghsIndepGrindNxt : allPcIndep ghsGrindNext   = true := rfl
private theorem ghsIndepGrindFl  : allPcIndep ghsGrindFail   = true := rfl
private theorem ghsIndepHitPre   : allPcIndep ghsHitPreBlk   = true := rfl
private theorem ghsIndepHitBr    : allPcIndep ghsHitBrBlk    = true := rfl

private theorem ghsPresHdr      : regFilePreserved [.x5, .x7, .x21, .x22, .x23, .x24, .x25, .x26] ghsHdrSym.res.st.regs = true := rfl
private theorem ghsPresAuthL3   : regFilePreserved [.x5, .x7] ghsAuthL3Sym.res.st.regs = true := rfl
private theorem ghsPresAuthLfA  : regFilePreserved [.x11] ghsAuthLfArgS.res.st.regs = true := rfl
private theorem ghsPresAuthLfS  : regFilePreserved [.x6] ghsAuthLfStS.res.st.regs = true := rfl
private theorem ghsPresDmArg    : regFilePreserved [.x12] ghsDmArgSym.res.st.regs = true := rfl
private theorem ghsPresPostDm   : regFilePreserved [.x5, .x8] ghsPostDmSym.res.st.regs = true := rfl
private theorem ghsPresHwotsArg : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] ghsHwotsArgSym.res.st.regs = true := rfl
private theorem ghsPresGrindSet : regFilePreserved [.x9, .x18, .x13, .x14, .x15, .x16, .x17] ghsGrindSetSym.res.st.regs = true := rfl
private theorem ghsPresGrindLp  : regFilePreserved [.x5, .x6] ghsGrindLpSym.res.st.regs = true := rfl
private theorem ghsPresGrindChk : regFilePreserved [.x5] ghsGrindChkSym.res.st.regs = true := rfl
private theorem ghsPresGrindBr1 : regFilePreserved [] ghsGrindBr1Sym.res.st.regs = true := rfl
private theorem ghsPresGrindBr2 : regFilePreserved [.x6, .x7] ghsGrindBr2Sym.res.st.regs = true := rfl
private theorem ghsPresGrindNxt : regFilePreserved [.x18] ghsGrindNxtSym.res.st.regs = true := rfl
private theorem ghsPresGrindFl  : regFilePreserved [.x10] ghsGrindFlSym.res.st.regs = true := rfl
private theorem ghsPresHitPre   : regFilePreserved [.x5, .x10] ghsHitPreSym.res.st.regs = true := rfl
private theorem ghsPresHitBr    : regFilePreserved [.x5] ghsHitBrSym.res.st.regs = true := rfl

private theorem ghsMemHdr      : ghsHdrSym.res.st.mem      = [] := rfl
private theorem ghsMemAuthL3   : ghsAuthL3Sym.res.st.mem   = [] := rfl
private theorem ghsMemAuthLfA  : ghsAuthLfArgS.res.st.mem  = [] := rfl
private theorem ghsMemAuthLfS  : ghsAuthLfStS.res.st.mem   = [] := rfl
private theorem ghsMemDmArg    : ghsDmArgSym.res.st.mem    = [] := rfl
private theorem ghsMemHwotsArg : ghsHwotsArgSym.res.st.mem = [] := rfl
private theorem ghsMemGrindSet : ghsGrindSetSym.res.st.mem = [] := rfl
private theorem ghsMemGrindChk : ghsGrindChkSym.res.st.mem = [] := rfl
private theorem ghsMemGrindBr1 : ghsGrindBr1Sym.res.st.mem = [] := rfl
private theorem ghsMemGrindBr2 : ghsGrindBr2Sym.res.st.mem = [] := rfl
private theorem ghsMemGrindNxt : ghsGrindNxtSym.res.st.mem = [] := rfl
private theorem ghsMemGrindFl  : ghsGrindFlSym.res.st.mem  = [] := rfl
private theorem ghsMemHitBr    : ghsHitBrSym.res.st.mem    = [] := rfl

/-! ### Shared Predicates & Ranges -/

/-- `(curL, curR)` stored in our `-176` frame: `curL` at `sp176 + 32`, `curR` at `sp176 + 0`. -/
def ghsCurPair (s : MachineState) (sp176 : Word) (curL curR : Node) : Prop :=
  NodeAt s (sp176 + 32#64) curL ∧ NodeAt s sp176 curR

def ghsAuthPrepClob : List Reg :=
  .x8 :: .x9 :: .x18 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: callerClob

def ghsAuthPrepRange (ly : Nat) (sp176 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly),
   (0x1360, 0x1378), (0x1600, 0x1780), (sp176.toNat - 144, sp176.toNat)]

/-- Continuation of `Scheme.searchLoop` after the first `hQuery (q ctr)` returned `ans`. -/
def searchLoopCont {α : Type} (q : Nat → Query) (dec : BitVec 256 → Option α) :
    Nat → Nat → BitVec 256 → OracleComp HashSpec (Option (Nat × α)) :=
  fun rem ctr ans =>
    match dec ans with
    | some v => pure (some (ctr, v))
    | none => searchLoop q dec rem (ctr + 1)

theorem searchLoop_succ_eq {α : Type} (q : Nat → Query) (dec : BitVec 256 → Option α)
    (rem ctr : Nat) :
    searchLoop q dec (rem + 1) ctr = (hQuery (q ctr) >>= searchLoopCont q dec rem ctr) := by
  simp only [searchLoop, searchLoopCont]; congr 1

/-! ### Part 1: Pure-`Steps` Sub-lemmas for `auth0` + `divmod_128_64` + `H_wots` `ctr = 0` -/

private theorem ghs_hdr_step {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (gd : GoodDigest) (ly : Nat) (hly : ly < 4)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x60#64)
    (hro : RodataAt s)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (ghsPosRem gd ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    ∃ s1 : MachineState,
      Steps image s 12 12 s1 ∧
      s1.pc = (if ly = 3 then SG_PC_ht_sign + 0x90#64 else SG_PC_ht_sign + 0xa4#64) ∧
      s1.getReg .x21 = BitVec.ofNat 64 (htTree ly gd.posNat) ∧
      s1.getReg .x22 = BitVec.ofNat 64 (gd.htLeafAt ly) ∧
      s1.getReg .x23 = BitVec.ofNat 64 ((gd.htLeafAt ly) ^^^ 1) ∧
      s1.getReg .x24 = BitVec.ofNat 64 (htN ly) ∧
      s1.getReg .x25 = BitVec.ofNat 64 (htL ly) ∧
      s1.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) ∧
      RegsPreserved [.x5, .x7, .x21, .x22, .x23, .x24, .x25, .x26] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hmeta := hro.htMeta ly hly
  have hmoff : ∀ off : Nat, off ≤ 120 → (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off).toNat = RODATA_LO + 128 * ly + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hv : ∀ off : Nat, off ≤ 120 → off % 8 = 0 → accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true :=
    fun off ho h8 => bgsAccessValid8 (by rw [hmoff off ho]; omega) (by rw [hmoff off ho]; omega)
  have hv0 : accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly)) 8 = true := by simpa using hv 0 (by omega) (by omega)
  have hst := symRun_reloc ghsHdrSym ghsIndepHdr (CodeAt.sub hs 24 12 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsHdrSym.res, Oblig.holds, Addr.eval, E.eval, h27, BitVec.add_zero,
          hv0, hv 8 (by omega) (by omega), hv 24 (by omega) (by omega), hv 32 (by omega) (by omega), and_self])
  set s1 := ghsHdrSym.res.st.toState s (ghsHdrSym.res.pc.eval s + ((SG_PC_ht_sign + 0x60#64) - 0x1000#64))
  obtain ⟨hlfEq, htrEq, _⟩ := ghsPosRem_step gd ly hly
  have hlfLt : gd.htLeafAt ly < 2 ^ 63 := lt_trans (gd_htLeafAt_lt gd hly) (by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)
  refine ⟨s1, Steps.of_eq hst (by simp [ghsHdrSym.res]) (by simp [ghsHdrSym.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    regsPreserved_of_sym ghsPresHdr s _, SymState.memEq_of_nil ghsMemHdr s _⟩
  · simp only [s1, SymState.toState_pc, ghsHdrSym.res, E.eval, CmpOp.eval, h20]
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  · simp only [s1, SymState.toState_getReg, ghsHdrSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h21, h27, BitVec.add_zero, hmeta.1]
    exact htrEq
  · simp only [s1, SymState.toState_getReg, ghsHdrSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h21, h27, BitVec.add_zero, hmeta.1]
    exact hlfEq
  · simp only [s1, SymState.toState_getReg, ghsHdrSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h21, h27, BitVec.add_zero, hmeta.1]
    rw [hlfEq]; exact bv_xor_one _ hlfLt
  · simp only [s1, SymState.toState_getReg, ghsHdrSym.res, RegFile.get, E.eval, Addr.eval, h27]; exact hmeta.2.1
  · simp only [s1, SymState.toState_getReg, ghsHdrSym.res, RegFile.get, E.eval, Addr.eval, h27]; exact hmeta.2.2.2.1
  · simp only [s1, SymState.toState_getReg, ghsHdrSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, h27, hmeta.2.2.2.2.1]
    exact ghs_htW_sub1_eq ly hly

private theorem ghs_auth0_l3_step {image : Image} (hc : GolfHtSignCode image)
    (l3Heap : L3Heap) (sib : Nat) (hsib : sib < 512)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x90#64)
    (hl3 : L3HeapInMem s l3Heap) (h23 : s.getReg .x23 = BitVec.ofNat 64 sib) :
    let auth0 := (l3Heap.level 0).getD sib 0
    ∃ t : MachineState,
      Steps image s 9 9 t ∧
      t.pc = SG_PC_ht_sign + 0xb4#64 ∧
      t.getReg .x10 = nodeLo0 auth0 ∧
      t.getReg .x11 = nodeLo1 auth0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit auth0) ∧
      RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have haddrToNat : (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + sib))).toNat = 0x50000 + 32 * (512 + sib) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; omega
  have hnd : NodeAt s (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + sib))) ((l3Heap.level 0).getD sib 0) :=
    (hl3.2 0 (by decide)).2 sib hsib
  have hstPre := symRun_reloc ghsAuthL3Sym ghsIndepAuthL3 (CodeAt.sub hc.hs 36 3 (by decide)) s hpc (by trivial)
  set s1 := ghsAuthL3Sym.res.st.toState s (ghsAuthL3Sym.res.pc.eval s + ((SG_PC_ht_sign + 0x90#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 39) := by
    rw [SymState.toState_pc]; dsimp only [ghsAuthL3Sym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x90#64 0x100c#64 (BitVec.ofNat 64 (4 * 39)) (by decide)
  have hs1pr : RegsPreserved [.x5, .x7] s s1 := regsPreserved_of_sym ghsPresAuthL3 s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemAuthL3 s _
  have hjal := sg_jal hc.hs 39 0xc81ff0ef#32 0x1ffc80#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1ffc80#21)
  have hs2pc : s2.pc = SG_PC_ht_subtree + 16#64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_1 : s2.getReg .x1 = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 40) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2_5 : s2.getReg .x5 = ADDR_L3_HEAP + BitVec.ofNat 64 (32 * (2 ^ (9 - 0) + sib)) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, ghsAuthL3Sym.res, RegFile.get, E.eval, BinOp.eval, h23]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_L3_HEAP, Nat.shiftLeft_eq]
    rw [show 2 ^ (5 % 2 ^ 64 % 64) = 32 from rfl]; omega
  obtain ⟨s3, hstLd, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr, hs3m⟩ :=
    ghs_loadNode_spec hc.hts _ (by rw [haddrToNat]; omega) (by rw [haddrToNat]; omega) s2 hs2pc hs2_5
  have hs3pc' : s3.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 40) := by rw [hs3pc, hs2_1]; decide
  have hj := hts_j hc.hs 40 0x0140006f#32 0x14#21 rfl rfl s3 hs3pc'
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
  refine ⟨s3.setPC (s3.pc + signExtend21 0x14#21),
    Steps.of_eq (((hstPre.trans hjal).trans hstLd).trans hj) (by simp [ghsAuthL3Sym.res]) (by simp [ghsAuthL3Sym.res]),
    by dsimp only [MachineState.setPC]; rw [hs3pc']; decide,
    by rw [MachineState.getReg_setPC, hs3_10, hs2m, hnd.1],
    by rw [MachineState.getReg_setPC, hs3_11, hs2m, hnd.2.1],
    by rw [MachineState.getReg_setPC, hs3_12, hs2m, hnd.2.2],
    fun r hr => by
      have h1 : r ≠ .x1 := by revert hr; cases r <;> decide
      have h57 : r ∉ [.x5, .x7] := by revert hr; cases r <;> decide
      have hld : r ∉ [.x10, .x11, .x12] := by revert hr; cases r <;> decide
      rw [MachineState.getReg_setPC, hs3pr r hld]
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs1pr r h57],
    fun a => by rw [MachineState.getMem_setPC, hs3m, hs2m]⟩

private theorem ghs_auth0_dm_step {image : Image} (hc : GolfHtSignCode image)
    (ly : Nat) (auth0 : Node) (hly : ly < 4) (hauthLt : auth0.toNat < 2 ^ 128)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0xb4#64)
    (hro : RodataAt s)
    (ha0 : s.getReg .x10 = nodeLo0 auth0) (ha1 : s.getReg .x11 = nodeLo1 auth0)
    (h19 : s.getReg .x19 = 0x1000#64) (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let (a0Rem, targetT) := auth0Strip ly auth0
    ∃ st cyc t,
      Steps image s st cyc t ∧
      st ≤ 660 ∧ cyc ≤ 670 ∧
      t.pc = SG_PC_ht_sign + 0xd0#64 ∧
      t.getReg .x8 = BitVec.ofNat 64 targetT ∧
      RegsPreserved (.x8 :: callerClob) s t ∧
      MemEqOutside [(0x10a0 + 16 * ly, 0x10b0 + 16 * ly)] s t ∧
      t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
      t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hmeta := hro.htMeta ly hly
  have hTpos : 0 < htCarryT ly := htCarryT_pos ly
  have hT63 : htCarryT ly < 2 ^ 63 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hm48 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 48#64).toNat = RODATA_LO + 128 * ly + 48 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  -- 1. `ld a2, 48(s11)` (`45`) + `jal ra, 0x19f8` (`46`)
  have hstArg := symRun_reloc ghsDmArgSym ghsIndepDmArg (CodeAt.sub hc.hs 45 1 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsDmArgSym.res, Oblig.holds, Addr.eval, E.eval, h27]
        exact bgsAccessValid8 (by rw [hm48]; omega) (by rw [hm48]; omega))
  set s1 := ghsDmArgSym.res.st.toState s (ghsDmArgSym.res.pc.eval s + ((SG_PC_ht_sign + 0xb4#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 46) := by
    rw [SymState.toState_pc]; dsimp only [ghsDmArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0xb4#64 0x1004#64 (BitVec.ofNat 64 (4 * 46)) (by decide)
  have hs1pr : RegsPreserved [.x12] s s1 := regsPreserved_of_sym ghsPresDmArg s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemDmArg s _
  have hjal := sg_jal hc.hs 46 0xc3dfe0ef#32 0x1fec3c#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1fec3c#21)
  have hs2pc : s2.pc = SG_PC_divmod_128_64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_1 : s2.getReg .x1 = SG_PC_ht_sign + 0xbc#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2_10 : s2.getReg .x10 = nodeLo0 auth0 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x10 (by decide), ha0]
  have hs2_11 : s2.getReg .x11 = nodeLo1 auth0 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x11 (by decide), ha1]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (htCarryT ly) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, ghsDmArgSym.res, RegFile.get, E.eval, Addr.eval, h27]
    exact hmeta.2.2.2.2.2.2.1
  -- 2. Call `divmod128_64_spec`
  obtain ⟨s3, kdm, cycdm, hkdm, hcycdm, hstDm, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr, hs3m⟩ :=
    divmod128_64_spec hc.dm128 s2 hs2pc (nodeLo0 auth0) (nodeLo1 auth0) (htCarryT ly) hTpos hT63 hs2_10 hs2_11 hs2_12
  have hVeq : (nodeLo0 auth0).toNat + (nodeLo1 auth0).toNat * 2 ^ 64 = auth0.toNat := node_lo_combine auth0 hauthLt
  rw [hVeq] at hs3_10 hs3_11 hs3_12
  have hs3pc' : s3.pc = SG_PC_ht_sign + 0xbc#64 := by rw [hs3pc, hs2_1]; decide
  have hs3_19 : s3.getReg .x19 = 0x1000#64 := by
    rw [hs3pr .x19 (by decide)]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x19 (by decide), h19]
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 ly := by
    rw [hs3pr .x20 (by decide)]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x20 (by decide), h20]
  -- 3. Store `CARRY_REM[1+ly]` + `s0 = a2` (`47..51`)
  have hcr0 : 0x1000#64 + (BitVec.ofNat 64 ly <<< 4) + 160#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_CARRY_REM, Nat.shiftLeft_eq]; omega
  have hcr8 : 0x1000#64 + (BitVec.ofNat 64 ly <<< 4) + 168#64 = ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_CARRY_REM, Nat.shiftLeft_eq]; omega
  have hcr0N : (0x1000#64 + (BitVec.ofNat 64 ly <<< 4) + 160#64).toNat = 0x10a0 + 16 * ly := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hcr8N : (0x1000#64 + (BitVec.ofNat 64 ly <<< 4) + 168#64).toNat = 0x10a8 + 16 * ly := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hcrNe : ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) ≠ ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [← hcr8, ← hcr0, hcr0N, hcr8N] at this; omega
  have hstPost := symRun_reloc ghsPostDmSym ghsIndepPostDm (CodeAt.sub hc.hs 47 5 (by decide)) s3 hs3pc'
    (by simp only [Result.obligs, Oblig.all, ghsPostDmSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_19, hs3_20]
        exact ⟨bgsAccessValid8 (by rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hcr8N]; omega)
                 (by rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hcr8N]; omega),
               bgsAccessValid8 (by rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hcr0N]; omega)
                 (by rw [show (4#64 : Word).toNat % 64 = 4 from rfl, hcr0N]; omega)⟩)
  set s4 := ghsPostDmSym.res.st.toState s3 (ghsPostDmSym.res.pc.eval s3 + ((SG_PC_ht_sign + 0xbc#64) - 0x1000#64))
  have hs4pc : s4.pc = SG_PC_ht_sign + 0xd0#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsPostDmSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0xbc#64 0x1014#64 0xd0#64 (by decide)
  have hs4pr : RegsPreserved [.x5, .x8] s3 s4 := regsPreserved_of_sym ghsPresPostDm s3 _
  have hs4m : MemEqOutside [(0x10a0 + 16 * ly, 0x10b0 + 16 * ly)] s3 s4 := by
    apply SymState.memEqOutside; intro kv hkv a ha
    have h0 := ha (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) (List.mem_cons_self ..)
    dsimp only [ghsPostDmSym.res] at hkv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval, BinOp.eval] at this
      rw [hs3_19, hs3_20, show (4#64 : Word).toNat % 64 = 4 from rfl, hcr8N] at this; omega
    · intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval, BinOp.eval] at this
      rw [hs3_19, hs3_20, show (4#64 : Word).toNat % 64 = 4 from rfl, hcr0N] at this; omega
  have hstrip : auth0Strip ly auth0 = (auth0.toNat / htCarryT ly, auth0.toNat % htCarryT ly) := rfl
  refine ⟨_, _, s4, ((hstArg.trans hjal).trans hstDm).trans hstPost,
    by dsimp only [ghsDmArgSym.res, ghsPostDmSym.res]; omega,
    by dsimp only [ghsDmArgSym.res, ghsPostDmSym.res]; omega,
    hs4pc,
    by simp only [s4, SymState.toState_getReg, ghsPostDmSym.res, RegFile.get, E.eval, hs3_12, hstrip],
    ?_,
    fun a ha => by rw [hs4m a ha, hs3m a]; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m],
    ?_, ?_⟩
  · intro r hr
    have h1 : r ≠ .x1 := by revert hr; cases r <;> decide
    have h12 : r ≠ .x12 := by revert hr; cases r <;> decide
    have hdm : r ∉ divmod128Clob := by revert hr; cases r <;> decide
    have hpost : r ∉ [.x5, .x8] := by revert hr; cases r <;> decide
    rw [hs4pr r hpost, hs3pr r hdm]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs1pr r (by simp [h12])]
  · rw [SymState.toState_getMem]; dsimp only [ghsPostDmSym.res, memEval]
    rw [if_neg (by simp only [Addr.eval, E.eval, BinOp.eval, hs3_19, hs3_20, show (4#64 : Word).toNat % 64 = 4 from rfl, hcr8]; exact hcrNe),
      if_pos (by simp only [Addr.eval, E.eval, BinOp.eval, hs3_19, hs3_20, show (4#64 : Word).toNat % 64 = 4 from rfl, hcr0])]
    exact hs3_10
  · rw [SymState.toState_getMem]; dsimp only [ghsPostDmSym.res, memEval]
    rw [if_pos (by simp only [Addr.eval, E.eval, BinOp.eval, hs3_19, hs3_20, show (4#64 : Word).toNat % 64 = 4 from rfl, hcr8])]
    exact hs3_11

private theorem ghs_hwots0_pre_step {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (ly tree lf : Nat) (curL curR : Node) (sp176 : Word)
    (hsp8 : sp176.toNat % 8 = 0) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0xd0#64)
    (hsp : s.getReg .x2 = sp176) (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 tree) (h22 : s.getReg .x22 = BitVec.ofNat 64 lf)
    (hcur : ghsCurPair s sp176 curL curR) :
    ∃ s1 : MachineState,
      Steps image s 14 14 s1 ∧
      s1.pc = SG_PC_hash_merge_m ∧
      s1.getReg .x1 = SG_PC_ht_sign + 0x108#64 ∧
      s1.getReg .x10 = ((((BitVec.ofNat 64 lf <<< 4) ||| BitVec.ofNat 64 ly) <<< 8) ||| 4#64) ∧
      s1.getReg .x11 = BitVec.ofNat 64 tree ∧
      s1.getReg .x12 = nodeLo0 curL ∧
      s1.getReg .x13 = nodeLo1 curL ∧
      s1.getReg .x14 = BitVec.ofNat 64 (nodeHiBit curL) <<< 8 ∧
      s1.getReg .x15 = nodeLo0 curR ∧
      s1.getReg .x16 = nodeLo1 curR ∧
      s1.getReg .x17 = BitVec.ofNat 64 (nodeHiBit curR) <<< 8 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hsoff : ∀ off : Nat, off ≤ 48 → (sp176 + BitVec.ofNat 64 off).toNat = sp176.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hv : ∀ off : Nat, off ≤ 48 → off % 8 = 0 → accessValid (sp176 + BitVec.ofNat 64 off) 8 = true :=
    fun off ho h8 => bgsAccessValid8 (by rw [hsoff off ho]; omega) (by rw [hsoff off ho]; omega)
  have hv0 : accessValid sp176 8 = true := by simpa using hv 0 (by omega) (by omega)
  have hst := symRun_reloc ghsHwotsArgSym ghsIndepHwotsArg (CodeAt.sub hs 52 13 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsHwotsArgSym.res, Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_zero,
          hv0, hv 8 (by omega) (by omega), hv 16 (by omega) (by omega), hv 32 (by omega) (by omega),
          hv 40 (by omega) (by omega), hv 48 (by omega) (by omega), and_self])
  set s0 := ghsHwotsArgSym.res.st.toState s (ghsHwotsArgSym.res.pc.eval s + ((SG_PC_ht_sign + 0xd0#64) - 0x1000#64))
  have hs0pc : s0.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 65) := by
    rw [SymState.toState_pc]; dsimp only [ghsHwotsArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0xd0#64 0x1034#64 (BitVec.ofNat 64 (4 * 65)) (by decide)
  have hs0pr : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s0 :=
    regsPreserved_of_sym ghsPresHwotsArg s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemHwotsArg s _
  have hjal := sg_jal hs 65 0xd34fe0ef#32 0x1fe534#21 rfl rfl s0 hs0pc
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x1fe534#21)
  have h40 : sp176 + 32#64 + 8#64 = sp176 + 40#64 := by bv_omega
  have h48 : sp176 + 32#64 + 16#64 = sp176 + 48#64 := by bv_omega
  refine ⟨s1, Steps.of_eq (hst.trans hjal) (by simp [ghsHwotsArgSym.res]) (by simp [ghsHwotsArgSym.res]),
    by dsimp only [s1, MachineState.setPC]; rw [hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, BinOp.eval, h20, h22]; rfl,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, h21],
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp]; exact hcur.1.1,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, ← h40]; exact hcur.1.2.1,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, ← h48, hcur.1.2.2]; rfl,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, BitVec.add_zero]; exact hcur.2.1,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp]; exact hcur.2.2.1,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0, SymState.toState_getReg, ghsHwotsArgSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp, hcur.2.2.2]; rfl,
    fun r hr => by
      have h1 : r ≠ .x1 := by revert hr; cases r <;> decide
      have ha : r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] := by revert hr; cases r <;> decide
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs0pr r ha],
    fun a => by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0m]⟩

private theorem ghs_grind_setup_step {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (ly : Nat) (hly : ly < 4) (baseHdr : Word)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x108#64)
    (hro : RodataAt s) (ht2 : s.getReg .x7 = baseHdr)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    ∃ t : MachineState,
      Steps image s 8 8 t ∧
      t.pc = SG_PC_ht_sign + 0x13c#64 ∧
      t.getReg .x9 = baseHdr ∧
      t.getReg .x18 = 0#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) ∧
      t.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly) ∧
      t.getReg .x16 = BitVec.ofNat 64 (htMaxCtr ly) ∧
      t.getReg .x17 = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
      RegsPreserved [.x9, .x18, .x13, .x14, .x15, .x16, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hmeta := hro.htMeta ly hly
  have hmoff : ∀ off : Nat, off ≤ 120 → (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off).toNat = RODATA_LO + 128 * ly + off :=
    fun off ho => by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
  have hv : ∀ off : Nat, off ≤ 120 → off % 8 = 0 → accessValid (DATA_BASE + BitVec.ofNat 64 (128 * ly) + BitVec.ofNat 64 off) 8 = true :=
    fun off ho h8 => bgsAccessValid8 (by rw [hmoff off ho]; omega) (by rw [hmoff off ho]; omega)
  have hst := symRun_reloc ghsGrindSetSym ghsIndepGrindSet (CodeAt.sub hs 66 7 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsGrindSetSym.res, Oblig.holds, Addr.eval, E.eval, h27,
          hv 56 (by omega) (by omega), hv 64 (by omega) (by omega), hv 72 (by omega) (by omega),
          hv 80 (by omega) (by omega), hv 88 (by omega) (by omega), and_self])
  set s1 := ghsGrindSetSym.res.st.toState s (ghsGrindSetSym.res.pc.eval s + ((SG_PC_ht_sign + 0x108#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 73) := by
    rw [SymState.toState_pc]; dsimp only [ghsGrindSetSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x108#64 0x101c#64 (BitVec.ofNat 64 (4 * 73)) (by decide)
  have hj := hts_j hs 73 0x0180006f#32 0x18#21 rfl rfl s1 hs1pc
  refine ⟨s1.setPC (s1.pc + signExtend21 0x18#21),
    Steps.of_eq (hst.trans hj) (by simp [ghsGrindSetSym.res]) (by simp [ghsGrindSetSym.res]),
    by dsimp only [MachineState.setPC]; rw [hs1pc]; decide,
    by simp only [MachineState.getReg_setPC, s1, SymState.toState_getReg, ghsGrindSetSym.res, RegFile.get, E.eval, ht2],
    by simp only [MachineState.getReg_setPC, s1, SymState.toState_getReg, ghsGrindSetSym.res, RegFile.get, E.eval],
    by simp only [MachineState.getReg_setPC, s1, SymState.toState_getReg, ghsGrindSetSym.res, RegFile.get, E.eval, Addr.eval, h27]; exact hmeta.2.2.2.2.2.2.2.2.2.1,
    by simp only [MachineState.getReg_setPC, s1, SymState.toState_getReg, ghsGrindSetSym.res, RegFile.get, E.eval, Addr.eval, h27]; exact hmeta.2.2.2.2.2.2.2.2.2.2.1,
    by simp only [MachineState.getReg_setPC, s1, SymState.toState_getReg, ghsGrindSetSym.res, RegFile.get, E.eval, Addr.eval, h27]; exact hmeta.2.2.2.2.2.2.2.2.2.2.2.1,
    by simp only [MachineState.getReg_setPC, s1, SymState.toState_getReg, ghsGrindSetSym.res, RegFile.get, E.eval, Addr.eval, h27]; exact hmeta.2.2.2.2.2.2.2.1,
    by simp only [MachineState.getReg_setPC, s1, SymState.toState_getReg, ghsGrindSetSym.res, RegFile.get, E.eval, Addr.eval, h27]; exact hmeta.2.2.2.2.2.2.2.2.1,
    fun r hr => by rw [MachineState.getReg_setPC]; exact regsPreserved_of_sym ghsPresGrindSet s _ r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil ghsMemGrindSet s _ a⟩

/-! ### Part 2: `ghs_auth0_hwots0_spec` (`24..73`) -/

/-- Full layer-entry through `auth0`, `divmod_128_64`, `CARRY_REM`, `H_wots` `ctr = 0`, and
    hoisting `a3..a7` into `grind_chk` (`SG_PC_ht_sign + 0x13c`). -/
theorem ghs_auth0_hwots0_spec {image : Image} (hc : GolfHtSignCode image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest)
    (ly : Nat) (curL curR : Node) (sp176 : Word)
    (hly : ly < 4)
    (hL3Lt : ∀ j < 512, ((l3Heap.level 0).getD j 0).toNat < 2 ^ 128)
    (hsp8 : sp176.toNat % 8 = 0) (hspLo : 0x100000 + 144 ≤ sp176.toNat) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x60#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hsp : s.getReg .x2 = sp176)
    (h19 : s.getReg .x19 = 0x1000#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (ghsPosRem gd ly))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hcur : ghsCurPair s sp176 curL curR) :
    let tree := htTree ly gd.posNat
    let lf := gd.htLeafAt ly
    let auth0Comp : OracleComp HashSpec Node :=
      if ly = 3 then pure (l3Heap.auth0 lf)
      else do let (raw, _) ← htLeafM skSeed ly tree (lf ^^^ 1) none; pure (merkleNodeOf raw)
    SimRun image s
      (do let auth0 ← auth0Comp
          let ans0 ← hQuery (wireHWots ly tree lf 0 curL curR)
          pure (auth0, ans0))
      26000
      (fun t res c =>
        let auth0 := res.1
        let ans0 := res.2
        let (a0Rem, targetT) := auth0Strip ly auth0
        t.pc = SG_PC_ht_sign + 0x13c#64 ∧
        t.getReg .x8 = BitVec.ofNat 64 targetT ∧
        t.getReg .x9 = hWotsBaseHdr ly lf curL curR ∧
        t.getReg .x18 = 0#64 ∧
        t.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) ∧
        t.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) ∧
        t.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly) ∧
        t.getReg .x16 = BitVec.ofNat 64 (htMaxCtr ly) ∧
        t.getReg .x17 = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
        t.getReg .x21 = BitVec.ofNat 64 tree ∧
        t.getReg .x22 = BitVec.ofNat 64 lf ∧
        t.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (htN ly) ∧
        t.getReg .x25 = BitVec.ofNat 64 (htL ly) ∧
        t.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) ∧
        RegsPreserved ghsAuthPrepClob s t ∧
        MemEqOutside (ghsAuthPrepRange ly sp176) s t ∧
        (ly < 3 → NodeAt t ADDR_AUTH0 auth0) ∧
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
        t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
        HWotsHbufTail t tree curL curR ∧
        t.getMem ADDR_HOUT = ans0.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans0.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans0.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans0.extractLsb' 192 64 ∧
        c.steps ≤ 26000 ∧
        c.cycles ≤ 182000) := by
  intro tree lf auth0Comp
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hlfLt : lf < htN ly := gd_htLeafAt_lt gd hly
  have hsibLt : lf ^^^ 1 < htN ly := gd_sib_lt gd hly
  have hsibNe : lf ^^^ 1 ≠ lf := xor_one_ne lf
  have hNle : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hlf1024 : lf < 1024 := by omega
  -- 1. Layer header (`24..35`)
  obtain ⟨s1, hstHdr, hs1pc, hs1_21, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26, hs1pr, hs1m⟩ :=
    ghs_hdr_step hc.hs gd ly hly s hpc hro h20 h21 h27
  have hs1ro : RodataAt s1 := hro.of_getMem_eq fun a _ => hs1m a
  have hs1sk : SkSeedInMem s1 skSeed := ⟨(hs1m _).trans hsk.1, (hs1m _).trans hsk.2⟩
  have hs1l3 : L3HeapInMem s1 l3Heap := ⟨hl3.1, fun k hk => ⟨(hl3.2 k hk).1, fun j hj =>
    ⟨(hs1m _).trans ((hl3.2 k hk).2 j hj).1, (hs1m _).trans ((hl3.2 k hk).2 j hj).2.1, (hs1m _).trans ((hl3.2 k hk).2 j hj).2.2⟩⟩⟩
  have hs1cur : ghsCurPair s1 sp176 curL curR :=
    ⟨⟨(hs1m _).trans hcur.1.1, (hs1m _).trans hcur.1.2.1, (hs1m _).trans hcur.1.2.2⟩,
     ⟨(hs1m _).trans hcur.2.1, (hs1m _).trans hcur.2.2.1, (hs1m _).trans hcur.2.2.2⟩⟩
  have hs1_2  : s1.getReg .x2  = sp176 := (hs1pr .x2 (by decide)).trans hsp
  have hs1_19 : s1.getReg .x19 = 0x1000#64 := (hs1pr .x19 (by decide)).trans h19
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 ly := (hs1pr .x20 (by decide)).trans h20
  have hs1_27 : s1.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs1pr .x27 (by decide)).trans h27
  -- 2. Auth0 (`36..44`) -> lands at `base + 0xb4`
  have hAuthRun : SimRun image s1 auth0Comp 25010
      (fun s2 auth0 c1 =>
        s2.pc = SG_PC_ht_sign + 0xb4#64 ∧
        s2.getReg .x10 = nodeLo0 auth0 ∧ s2.getReg .x11 = nodeLo1 auth0 ∧
        auth0.toNat < 2 ^ 128 ∧
        RegsPreserved callerClob s1 s2 ∧
        MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (sp176.toNat - 144, sp176.toNat)] s1 s2 ∧
        (ly < 3 → NodeAt s2 ADDR_AUTH0 auth0) ∧
        c1.steps ≤ 25010 ∧ c1.cycles ≤ 180010) := by
    by_cases hly3 : ly = 3
    · subst hly3
      have hsib512 : lf ^^^ 1 < 512 := by
        have : htN 3 = 416 := rfl; omega
      rw [if_pos rfl] at hs1pc
      obtain ⟨s2, hstL3, hs2pc, hs2_10, hs2_11, _, hs2pr, hs2m⟩ :=
        ghs_auth0_l3_step hc l3Heap (lf ^^^ 1) hsib512 s1 hs1pc hs1l3 hs1_23
      have hauthEq : auth0Comp = pure ((l3Heap.level 0).getD (lf ^^^ 1) 0) := by
        simp only [auth0Comp, ↓reduceIte]; rfl
      rw [hauthEq]
      refine (SimRun.of_steps_val _ hstL3).conseq (by decide) ?_
      rintro t' _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hs2pc, hs2_10, hs2_11, hL3Lt (lf ^^^ 1) hsib512, hs2pr.sgWeaken (by decide),
        fun a _ => hs2m a, fun h => by omega, by decide, by decide⟩
    · have hlyLt3 : ly < 3 := by omega
      rw [if_neg hly3] at hs1pc
      -- `41`: `addi a1, s7, 0` + `42`: `jal ra, 0x2a30`
      have hstA := symRun_reloc ghsAuthLfArgS ghsIndepAuthLfA (CodeAt.sub hc.hs 41 1 (by decide)) s1 hs1pc (by trivial)
      set s1a := ghsAuthLfArgS.res.st.toState s1 (ghsAuthLfArgS.res.pc.eval s1 + ((SG_PC_ht_sign + 0xa4#64) - 0x1000#64))
      have hs1apc : s1a.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 42) := by
        rw [SymState.toState_pc]; dsimp only [ghsAuthLfArgS.res, E.eval]
        exact bv_reloc_off SG_PC_ht_sign 0xa4#64 0x1004#64 (BitVec.ofNat 64 (4 * 42)) (by decide)
      have hs1apr : RegsPreserved [.x11] s1 s1a := regsPreserved_of_sym ghsPresAuthLfA s1 _
      have hs1am : ∀ a, s1a.getMem a = s1.getMem a := SymState.memEq_of_nil ghsMemAuthLfA s1 _
      have hjal := sg_jal hc.hs 42 0xc85ff0ef#32 0x1ffc84#21 rfl rfl s1a hs1apc
      set s1b := (s1a.setReg .x1 (s1a.pc + 4#64)).setPC (s1a.pc + signExtend21 0x1ffc84#21)
      have hs1bpc : s1b.pc = SG_PC_ht_subtree + 32#64 := by dsimp only [s1b, MachineState.setPC]; rw [hs1apc]; decide
      have hs1b_1 : s1b.getReg .x1 = SG_PC_ht_sign + 0xac#64 := by
        dsimp only [s1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1apc]; decide
      have hs1bm : ∀ a, s1b.getMem a = s1.getMem a := fun a => by
        dsimp only [s1b]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1am]
      have hs1bpr : RegsPreserved [.x1, .x11] s1 s1b := fun r hr => by
        have h1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
        have h11 : r ≠ .x11 := fun h => hr (h ▸ by simp)
        dsimp only [s1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs1apr r (by simp [h11])]
      have hs1b_11 : s1b.getReg .x11 = BitVec.ofNat 64 (lf ^^^ 1) := by
        dsimp only [s1b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        simp only [s1a, SymState.toState_getReg, ghsAuthLfArgS.res, RegFile.get, E.eval, hs1_23]; rfl
      have hpre2 : Steps image s1 2 2 s1b := Steps.of_eq (hstA.trans hjal) (by simp [ghsAuthLfArgS.res]) (by simp [ghsAuthLfArgS.res])
      have hlfRun := SimRun.steps_then hpre2
        (ghs_htsNotPre_auth0_spec hc.htl hc.hts skSeed ly tree lf (lf ^^^ 1) sp176 hlyLt3 hlfLt hsibLt hsibNe
          hsp8 (by omega) (by omega) s1b hs1bpc ⟨(hs1bm _).trans hs1sk.1, (hs1bm _).trans hs1sk.2⟩
          ((hs1bpr .x2 (by decide)).trans hs1_2) hs1b_11 ((hs1bpr .x20 (by decide)).trans hs1_20)
          ((hs1bpr .x21 (by decide)).trans hs1_21) ((hs1bpr .x22 (by decide)).trans hs1_22)
          ((hs1bpr .x24 (by decide)).trans hs1_24) ((hs1bpr .x25 (by decide)).trans hs1_25)
          ((hs1bpr .x26 (by decide)).trans hs1_26))
      have hauthEq : auth0Comp = (do let (raw, _) ← htLeafM skSeed ly tree (lf ^^^ 1) none; pure (merkleNodeOf raw)) := by
        simp only [auth0Comp, hly3, ↓reduceIte]
      rw [hauthEq]
      -- After `0x2a30`: `43` (`addi t1, s3, 864`) + `44` (`jal t6, store_node`) + `store_node` (5) = 7 steps!
      have hpostSt : ∀ (s1c : MachineState) (auth0 : Node),
          s1c.pc = SG_PC_ht_sign + 0xac#64 → s1c.getReg .x19 = 0x1000#64 →
          s1c.getReg .x10 = nodeLo0 auth0 → s1c.getReg .x11 = nodeLo1 auth0 →
          s1c.getReg .x12 = BitVec.ofNat 64 (nodeHiBit auth0) →
          ∃ s2, Steps image s1c 7 7 s2 ∧ s2.pc = SG_PC_ht_sign + 0xb4#64 ∧
            s2.getReg .x10 = nodeLo0 auth0 ∧ s2.getReg .x11 = nodeLo1 auth0 ∧
            RegsPreserved [.x6, .x31] s1c s2 ∧ MemEqOutside [(0x1360, 0x1378)] s1c s2 ∧
            NodeAt s2 ADDR_AUTH0 auth0 := by
        intro s1c auth0 hpcC h19C ha0C ha1C ha2C
        have hstS := symRun_reloc ghsAuthLfStS ghsIndepAuthLfS (CodeAt.sub hc.hs 43 1 (by decide)) s1c hpcC (by trivial)
        set s1d := ghsAuthLfStS.res.st.toState s1c (ghsAuthLfStS.res.pc.eval s1c + ((SG_PC_ht_sign + 0xac#64) - 0x1000#64))
        have hs1dpc : s1d.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 44) := by
          rw [SymState.toState_pc]; dsimp only [ghsAuthLfStS.res, E.eval]
          exact bv_reloc_off SG_PC_ht_sign 0xac#64 0x1004#64 (BitVec.ofNat 64 (4 * 44)) (by decide)
        have hs1dpr : RegsPreserved [.x6] s1c s1d := regsPreserved_of_sym ghsPresAuthLfS s1c _
        have hs1dm : ∀ a, s1d.getMem a = s1c.getMem a := SymState.memEq_of_nil ghsMemAuthLfS s1c _
        have hjalT6 := ghs_jal_t6 hc.hs 44 0x1d000fef#32 0x1d0#21 rfl rfl s1d hs1dpc
        set s1e := (s1d.setReg .x31 (s1d.pc + 4#64)).setPC (s1d.pc + signExtend21 0x1d0#21)
        have hs1epc : s1e.pc = SG_PC_ht_sign + 0x280#64 := by dsimp only [s1e, MachineState.setPC]; rw [hs1dpc]; decide
        have hs1e_31 : s1e.getReg .x31 = SG_PC_ht_sign + 0xb4#64 := by
          dsimp only [s1e]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1dpc]; decide
        have hs1e_6 : s1e.getReg .x6 = ADDR_AUTH0 := by
          dsimp only [s1e]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [s1d, SymState.toState_getReg, ghsAuthLfStS.res, RegFile.get, E.eval, BinOp.eval, h19C]; decide
        obtain ⟨s2, hstSN, hs2pc, _, hs2pr, hs2m, hm0, hm8, hm16⟩ :=
          ghs_storeNode_spec hc.hs ADDR_AUTH0 (by decide) (by decide) s1e hs1epc hs1e_6
        have hs1epr : RegsPreserved [.x6, .x31] s1c s1e := fun r hr => by
          have h6 : r ≠ .x6 := fun h => hr (h ▸ by simp)
          have h31 : r ≠ .x31 := fun h => hr (h ▸ by simp)
          dsimp only [s1e]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm, hs1dpr r (by simp [h6])]
        refine ⟨s2, Steps.of_eq ((hstS.trans hjalT6).trans hstSN) (by simp [ghsAuthLfStS.res]) (by simp [ghsAuthLfStS.res]),
          by rw [hs2pc, hs1e_31]; decide,
          (hs2pr .x10 (by decide)).trans ((hs1epr .x10 (by decide)).trans ha0C),
          (hs2pr .x11 (by decide)).trans ((hs1epr .x11 (by decide)).trans ha1C),
          (hs1epr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide)),
          fun a ha => by
            rw [hs2m a (by simpa [ADDR_AUTH0] using ha)]; dsimp only [s1e]
            rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1dm],
          ⟨hm0.trans ((hs1epr .x10 (by decide)).trans ha0C),
           hm8.trans ((hs1epr .x11 (by decide)).trans ha1C),
           hm16.trans ((hs1epr .x12 (by decide)).trans ha2C)⟩⟩
      have hcomb := hlfRun.bind (ideal₂ := fun auth0 => pure auth0) (m₂ := 7)
        (P₂ := fun _ _ _ s2 auth0 c2 =>
          s2.pc = SG_PC_ht_sign + 0xb4#64 ∧ s2.getReg .x10 = nodeLo0 auth0 ∧ s2.getReg .x11 = nodeLo1 auth0 ∧
          auth0.toNat < 2 ^ 128 ∧ RegsPreserved callerClob s1 s2 ∧
          MemEqOutside [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (sp176.toNat - 144, sp176.toNat)] s1 s2 ∧
          (ly < 3 → NodeAt s2 ADDR_AUTH0 auth0) ∧ c2.steps ≤ 7 ∧ c2.cycles ≤ 7)
        (fun s1c auth0 _ hP _ => by
          obtain ⟨c1', ⟨hpcC, ha0C, ha1C, ha2C, hltC, hprC, hmC, _, _⟩, _, rfl⟩ := hP
          have hpcC' : s1c.pc = SG_PC_ht_sign + 0xac#64 := by rw [hpcC, hs1b_1]; decide
          have h19C : s1c.getReg .x19 = 0x1000#64 := (hprC .x19 (by decide)).trans ((hs1bpr .x19 (by decide)).trans hs1_19)
          obtain ⟨s2, hst7, hs2pc, hs2_10, hs2_11, hs2pr, hs2m, hs2nd⟩ := hpostSt s1c auth0 hpcC' h19C ha0C ha1C ha2C
          refine (SimRun.of_steps_val auth0 hst7).conseq le_rfl ?_
          rintro t' _ _ ⟨rfl, rfl, rfl⟩ _
          exact ⟨hs2pc, hs2_10, hs2_11, hltC,
            ((hs1bpr.sgWeaken (by decide)).sgComp hprC).sgComp (hs2pr.sgWeaken (by decide)),
            fun a ha => by
              rw [hs2m a (fun r hr => by simp at hr; subst hr; exact ha (0x1360, 0x1378) (by simp)),
                hmC a (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl
                  · exact ha (0x1000, 0x1060) (by simp)
                  · exact ha (0x1600, 0x1780) (by simp)
                  · exact ha (sp176.toNat - 144, sp176.toNat) (by simp)), hs1bm],
            fun _ => hs2nd, le_rfl, le_rfl⟩)
      rw [show auth0Comp = ((do let (raw, _) ← htLeafM skSeed ly tree (lf ^^^ 1) none; pure (merkleNodeOf raw)) >>= pure) by
        rw [bind_pure]; exact hauthEq] at *
      rw [bind_pure] at hcomb
      refine hcomb.conseq (by omega) ?_
      rintro t auth0 c ⟨_, _, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, h7, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, h7, by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩
  -- 3. Bind `auth0` into `divmod_128_64` + `H_wots` `ctr = 0` + grind setup
  have h12 := SimRun.steps_then hstHdr hAuthRun
  have hfinal := h12.bind
    (ideal₂ := fun auth0 => do let ans0 ← hQuery (wireHWots ly tree lf 0 curL curR); pure (auth0, ans0))
    (m₂ := 705)
    (P₂ := fun _ _ _ t res c2 =>
      let auth0 := res.1; let ans0 := res.2; let (a0Rem, targetT) := auth0Strip ly auth0
      t.pc = SG_PC_ht_sign + 0x13c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 targetT ∧
      t.getReg .x9 = hWotsBaseHdr ly lf curL curR ∧ t.getReg .x18 = 0#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) ∧ t.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly) ∧ t.getReg .x16 = BitVec.ofNat 64 (htMaxCtr ly) ∧
      t.getReg .x17 = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
      t.getReg .x21 = BitVec.ofNat 64 tree ∧ t.getReg .x22 = BitVec.ofNat 64 lf ∧
      t.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x24 = BitVec.ofNat 64 (htN ly) ∧
      t.getReg .x25 = BitVec.ofNat 64 (htL ly) ∧ t.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) ∧
      RegsPreserved ghsAuthPrepClob s t ∧ MemEqOutside (ghsAuthPrepRange ly sp176) s t ∧
      (ly < 3 → NodeAt t ADDR_AUTH0 auth0) ∧
      t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
      t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
      HWotsHbufTail t tree curL curR ∧
      t.getMem ADDR_HOUT = ans0.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans0.extractLsb' 64 64 ∧
      t.getMem (ADDR_HOUT + 16#64) = ans0.extractLsb' 128 64 ∧ t.getMem (ADDR_HOUT + 24#64) = ans0.extractLsb' 192 64 ∧
      c2.steps ≤ 705 ∧ c2.cycles ≤ 715 + ORACLE_QUERY_RISCV_CYCLES)
    (fun s2 auth0 _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hs2_10, hs2_11, hauthLt, hs2pr1, hs2m1, hs2auth0, _, _⟩, _, rfl⟩ := hP2
      have hs2ro : RodataAt s2 := hs1ro.of_memEqOutside hs2m1 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
      have hs2cur : ghsCurPair s2 sp176 curL curR := by
        have hdisj : ∀ off : Nat, off ≤ 48 → ∀ r ∈ [(0x1000, 0x1060), (0x1360, 0x1378), (0x1600, 0x1780), (sp176.toNat - 144, sp176.toNat)],
            (sp176 + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (sp176 + BitVec.ofNat 64 off).toNat := fun off ho r hr => by
          have htn : (sp176 + BitVec.ofNat 64 off).toNat = sp176.toNat + off := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [htn]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega
        have h0 : s2.getMem sp176 = s1.getMem sp176 := hs2m1 sp176 (by simpa using hdisj 0 (by omega))
        have h40 : sp176 + 32#64 + 8#64 = sp176 + 40#64 := by bv_omega
        have h48 : sp176 + 32#64 + 16#64 = sp176 + 48#64 := by bv_omega
        exact ⟨⟨(hs2m1 _ (hdisj 32 (by omega))).trans hs1cur.1.1,
                (by rw [h40]; exact (hs2m1 _ (hdisj 40 (by omega))).trans (by rw [← h40]; exact hs1cur.1.2.1)),
                (by rw [h48]; exact (hs2m1 _ (hdisj 48 (by omega))).trans (by rw [← h48]; exact hs1cur.1.2.2))⟩,
               ⟨h0.trans hs1cur.2.1, (hs2m1 _ (hdisj 8 (by omega))).trans hs1cur.2.2.1,
                (hs2m1 _ (hdisj 16 (by omega))).trans hs1cur.2.2.2⟩⟩
      obtain ⟨stdm, cycdm, s3, hstDm, hstdm, hcycdm, hs3pc, hs3_8, hs3pr, hs3m, hs3cr0, hs3cr8⟩ :=
        ghs_auth0_dm_step hc ly auth0 hly hauthLt s2 hs2pc hs2ro hs2_10 hs2_11
          ((hs2pr1 .x19 (by decide)).trans hs1_19) ((hs2pr1 .x20 (by decide)).trans hs1_20)
          ((hs2pr1 .x27 (by decide)).trans hs1_27)
      have hs3cur : ghsCurPair s3 sp176 curL curR := by
        have hdisj : ∀ off : Nat, off ≤ 48 → ∀ r ∈ [(0x10a0 + 16 * ly, 0x10b0 + 16 * ly)],
            (sp176 + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (sp176 + BitVec.ofNat 64 off).toNat := fun off ho r hr => by
          have htn : (sp176 + BitVec.ofNat 64 off).toNat = sp176.toNat + off := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          simp at hr; subst hr; rw [htn]; omega
        have h40 : sp176 + 32#64 + 8#64 = sp176 + 40#64 := by bv_omega
        have h48 : sp176 + 32#64 + 16#64 = sp176 + 48#64 := by bv_omega
        exact ⟨⟨(hs3m _ (hdisj 32 (by omega))).trans hs2cur.1.1,
                (by rw [h40]; exact (hs3m _ (hdisj 40 (by omega))).trans (by rw [← h40]; exact hs2cur.1.2.1)),
                (by rw [h48]; exact (hs3m _ (hdisj 48 (by omega))).trans (by rw [← h48]; exact hs2cur.1.2.2))⟩,
               ⟨(hs3m sp176 (by simpa using hdisj 0 (by omega))).trans hs2cur.2.1,
                (hs3m _ (hdisj 8 (by omega))).trans hs2cur.2.2.1,
                (hs3m _ (hdisj 16 (by omega))).trans hs2cur.2.2.2⟩⟩
      obtain ⟨s4, hstHwPre, hs4pc, hs4_1, hs4_10, hs4_11, hs4_12, hs4_13, hs4_14, hs4_15, hs4_16, hs4_17, hs4pr, hs4m⟩ :=
        ghs_hwots0_pre_step hc.hs ly tree lf curL curR sp176 hsp8 hspHi s3 hs3pc
          ((hs3pr .x2 (by decide)).trans ((hs2pr1 .x2 (by decide)).trans hs1_2))
          ((hs3pr .x20 (by decide)).trans ((hs2pr1 .x20 (by decide)).trans hs1_20))
          ((hs3pr .x21 (by decide)).trans ((hs2pr1 .x21 (by decide)).trans hs1_21))
          ((hs3pr .x22 (by decide)).trans ((hs2pr1 .x22 (by decide)).trans hs1_22)) hs3cur
      have hhwRun := SimRun.steps_then (hstDm.trans hstHwPre)
        (ghs_hashMergeM_hwots0_spec hc.htl.hmm s4 hs4pc ly tree lf curL curR hly hlf1024
          hs4_10 hs4_11 hs4_12 hs4_13 hs4_14 hs4_15 hs4_16 hs4_17)
      have hs4ro : RodataAt s4 := (hs2ro.of_memEqOutside hs3m (fun r hr => by simp at hr; subst hr; omega)).of_getMem_eq fun a _ => hs4m a
      have hbindHw := hhwRun.bind (ideal₂ := fun ans0 => pure (auth0, ans0)) (m₂ := 8)
        (P₂ := fun _ _ _ t res c3 =>
          let (a0Rem, targetT) := auth0Strip ly res.1
          t.pc = SG_PC_ht_sign + 0x13c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 targetT ∧
          t.getReg .x9 = hWotsBaseHdr ly lf curL curR ∧ t.getReg .x18 = 0#64 ∧
          t.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) ∧ t.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) ∧
          t.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly) ∧ t.getReg .x16 = BitVec.ofNat 64 (htMaxCtr ly) ∧
          t.getReg .x17 = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) ∧
          t.getReg .x21 = BitVec.ofNat 64 tree ∧ t.getReg .x22 = BitVec.ofNat 64 lf ∧
          t.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1) ∧ t.getReg .x24 = BitVec.ofNat 64 (htN ly) ∧
          t.getReg .x25 = BitVec.ofNat 64 (htL ly) ∧ t.getReg .x26 = BitVec.ofNat 64 (htW ly - 1) ∧
          RegsPreserved ghsAuthPrepClob s t ∧ MemEqOutside (ghsAuthPrepRange ly sp176) s t ∧
          (ly < 3 → NodeAt t ADDR_AUTH0 res.1) ∧
          t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)) = BitVec.ofNat 64 (a0Rem % 2 ^ 64) ∧
          t.getMem (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64) = BitVec.ofNat 64 (a0Rem / 2 ^ 64) ∧
          HWotsHbufTail t tree curL curR ∧
          t.getMem ADDR_HOUT = res.2.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = res.2.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = res.2.extractLsb' 128 64 ∧ t.getMem (ADDR_HOUT + 24#64) = res.2.extractLsb' 192 64 ∧
          c3.steps ≤ 8 ∧ c3.cycles ≤ 8)
        (fun s5 ans0 _ hP5 _ => by
          obtain ⟨c5, ⟨hs5pc, hs5_7, hs5tail, hs5h0, hs5h8, hs5h16, hs5h24, hs5pr, hs5m, _⟩, _, rfl⟩ := hP5
          have hs5pc' : s5.pc = SG_PC_ht_sign + 0x108#64 := by rw [hs5pc, hs4_1]; decide
          have hs5ro : RodataAt s5 := hs4ro.of_memEqOutside hs5m (fun r hr => by simp [hashBufRange] at hr; subst hr; omega)
          have hs5_27 : s5.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) :=
            (hs5pr .x27 (by decide)).trans ((hs4pr .x27 (by decide)).trans ((hs3pr .x27 (by decide)).trans ((hs2pr1 .x27 (by decide)).trans hs1_27)))
          obtain ⟨t, hstG, htpc, ht9, ht18, ht13, ht14, ht15, ht16, ht17, htpr, htm⟩ :=
            ghs_grind_setup_step hc.hs ly hly (hWotsBaseHdr ly lf curL curR) s5 hs5pc' hs5ro hs5_7 hs5_27
          refine (SimRun.of_steps_val (auth0, ans0) hstG).conseq le_rfl ?_
          rintro t' _ _ ⟨hteq, rfl, rfl⟩ _; rw [hteq]
          have hpr_s_t : RegsPreserved ghsAuthPrepClob s t :=
            (((((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp
              (hs3pr.sgWeaken (by decide))).sgComp (hs4pr.sgWeaken (by decide))).sgComp
              (hs5pr.sgWeaken (by decide))).sgComp (htpr.sgWeaken (by decide))
          have hpr_s3_t : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18] s3 t :=
            ((hs4pr.sgWeaken (by decide)).sgComp (hs5pr.sgWeaken (by decide))).sgComp (htpr.sgWeaken (by decide))
          have hpr_s1_t : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x28, .x29, .x30, .x31] s1 t :=
            ((hs2pr1.sgWeaken (by decide)).sgComp (hs3pr.sgWeaken (by decide))).sgComp (hpr_s3_t.sgWeaken (by decide))
          have hm_s3_t : MemEqOutside [(0x1000, 0x1060)] s3 t := fun a ha => by
            rw [htm a, hs5m a (by simpa [hashBufRange] using ha), hs4m a]
          have hm_s2_t : MemEqOutside [(0x1000, 0x1060), (0x10a0 + 16 * ly, 0x10b0 + 16 * ly)] s2 t := fun a ha => by
            rw [hm_s3_t a (fun r hr => by simp at hr; subst hr; exact ha (0x1000, 0x1060) (by simp)),
              hs3m a (fun r hr => by simp at hr; subst hr; exact ha (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) (by simp))]
          have hcr0N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly)).toNat = 0x10a0 + 16 * ly := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
          have hcr8N : (ADDR_CARRY_REM + BitVec.ofNat 64 (16 + 16 * ly) + 8#64).toNat = 0x10a8 + 16 * ly := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY_REM]; omega
          refine ⟨htpc, (hpr_s3_t .x8 (by decide)).trans hs3_8, ht9, ht18, ht13, ht14, ht15, ht16, ht17,
            (hpr_s1_t .x21 (by decide)).trans hs1_21, (hpr_s1_t .x22 (by decide)).trans hs1_22,
            (hpr_s1_t .x23 (by decide)).trans hs1_23, (hpr_s1_t .x24 (by decide)).trans hs1_24,
            (hpr_s1_t .x25 (by decide)).trans hs1_25, (hpr_s1_t .x26 (by decide)).trans hs1_26,
            hpr_s_t,
            fun a ha => by
              rw [hm_s2_t a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ha (0x1000, 0x1060) (by simp [ghsAuthPrepRange])
                · exact ha (0x10a0 + 16 * ly, 0x10b0 + 16 * ly) (by simp [ghsAuthPrepRange])),
                hs2m1 a (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl
                  · exact ha (0x1000, 0x1060) (by simp [ghsAuthPrepRange])
                  · exact ha (0x1360, 0x1378) (by simp [ghsAuthPrepRange])
                  · exact ha (0x1600, 0x1780) (by simp [ghsAuthPrepRange])
                  · exact ha (sp176.toNat - 144, sp176.toNat) (by simp [ghsAuthPrepRange])), hs1m],
            fun hlt3 => (hs2auth0 hlt3).of_memEqOutside hm_s2_t
              (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
              (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp [ADDR_AUTH0]; try omega))
              (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp [ADDR_AUTH0]; try omega)),
            (hm_s3_t _ (fun r hr => by simp at hr; subst hr; rw [hcr0N]; omega)).trans hs3cr0,
            (hm_s3_t _ (fun r hr => by simp at hr; subst hr; rw [hcr8N]; omega)).trans hs3cr8,
            ⟨(htm _).trans hs5tail.1, (htm _).trans hs5tail.2.1, (htm _).trans hs5tail.2.2.1,
             (htm _).trans hs5tail.2.2.2.1, (htm _).trans hs5tail.2.2.2.2.1, (htm _).trans hs5tail.2.2.2.2.2.1,
             (htm _).trans hs5tail.2.2.2.2.2.2⟩,
            (htm _).trans hs5h0, (htm _).trans hs5h8, (htm _).trans hs5h16, (htm _).trans hs5h24,
            le_rfl, le_rfl⟩)
      refine hbindHw.conseq (by omega) ?_
      rintro t res c ⟨_, ans0, cA, cB, ⟨cA', ⟨_, _, _, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hstB, hcycB⟩, _, rfl⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
        by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩)
  have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  refine hfinal.conseq (by omega) ?_
  rintro t res c ⟨_, auth0, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩

/-! ### Part 3: `ghs_grind_chk_spec` (`74..89`, tight `≤ 50` steps, `≤ 66 + ORACLE_QUERY_RISCV_CYCLES` cyc/iter) -/

/-- Pure `Steps` single check (`79..85`): loads `ADDR_HOUT` via `0x2a20`, calls `divmod_144_nhtx`,
    checks `q < K_T_lim` and `q % T = targetT`. -/
private theorem ghs_grind_chk_once {image : Image} (hc : GolfHtSignCode image)
    (ly targetT : Nat) (ans : BitVec 256)
    (hly : ly < 4) (htgt : targetT < htCarryT ly)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x13c#64)
    (hro : RodataAt s)
    (h8  : s.getReg .x8  = BitVec.ofNat 64 targetT)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly))
    (h19 : s.getReg .x19 = 0x1000#64)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly))
    (hm0  : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8  : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ st cyc t,
      Steps image s st cyc t ∧
      st ≤ 36 ∧ cyc ≤ 52 ∧
      (match decodeHWotsTarget ly targetT ans with
       | some wdigs =>
         t.pc = SG_PC_ht_sign + 0x168#64 ∧
         ∃ rk < N_HTX ly, unrankWots ly rk = wdigs ∧
           t.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) ∧
           t.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)
       | none =>
         t.pc = SG_PC_ht_sign + 0x158#64) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hmeta := hro.htMeta ly hly
  have hTpos : 0 < htCarryT ly := htCarryT_pos ly
  have hT64 : htCarryT ly < 2 ^ 64 := (hWots_carryT_bounds ly hly).2
  have hkt64 : K_HIT_144 * htCarryT ly < 2 ^ 64 := hWots_ktLim_lt64 ly hly
  have hq64 : hWotsX144 ans / N_HTX ly < 2 ^ 64 := hWots_q_lt64 ly ans
  have hXeq : (ans.extractLsb' 0 64).toNat + (ans.extractLsb' 64 64).toNat * 2 ^ 64 +
      ((ans.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 = hWotsX144 ans := (hWotsX144_eq_words ans).symm
  -- 1. `79`: `addi t0, s3, 64` + `80`: `jal ra, 0x2a20` + `load_node` (`4`) + `81`: `jal ra, 0x1994` + `divmod_144_nhtx` (`≤ 25/37`)
  have hstPre := symRun_reloc ghsGrindChkSym ghsIndepGrindChk (CodeAt.sub hc.hs 79 1 (by decide)) s hpc (by trivial)
  set s1 := ghsGrindChkSym.res.st.toState s (ghsGrindChkSym.res.pc.eval s + ((SG_PC_ht_sign + 0x13c#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 80) := by
    rw [SymState.toState_pc]; dsimp only [ghsGrindChkSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x13c#64 0x1004#64 (BitVec.ofNat 64 (4 * 80)) (by decide)
  have hs1pr : RegsPreserved [.x5] s s1 := regsPreserved_of_sym ghsPresGrindChk s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemGrindChk s _
  have hjalLd := sg_jal hc.hs 80 0xbddff0ef#32 0x1ffbdc#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1ffbdc#21)
  have hs2pc : s2.pc = SG_PC_ht_subtree + 16#64 := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_1 : s2.getReg .x1 = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 81) := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2_5 : s2.getReg .x5 = ADDR_HOUT := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, ghsGrindChkSym.res, RegFile.get, E.eval, BinOp.eval, h19]; decide
  obtain ⟨s3, hstLd, hs3pc, hs3_10, hs3_11, hs3_12, hs3pr, hs3m⟩ :=
    ghs_loadNode_spec hc.hts ADDR_HOUT (by decide) (by decide) s2 hs2pc hs2_5
  have hs3pc' : s3.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 81) := by rw [hs3pc, hs2_1]; decide
  have hjalDm := sg_jal hc.hs 81 0xb4dfe0ef#32 0x1feb4c#21 rfl rfl s3 hs3pc'
  set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1feb4c#21)
  have hs4pc : s4.pc = SG_PC_divmod_144_nhtx := by dsimp only [s4, MachineState.setPC]; rw [hs3pc']; decide
  have hs4_1 : s4.getReg .x1 = SG_PC_ht_sign + 0x148#64 := by
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc']; decide
  have hs4pr_s : RegsPreserved [.x1, .x5, .x10, .x11, .x12] s s4 := fun r hr => by
    have h1 : r ≠ .x1 := by revert hr; cases r <;> decide
    have h5 : r ≠ .x5 := by revert hr; cases r <;> decide
    have hld : r ∉ [.x10, .x11, .x12] := by revert hr; cases r <;> decide
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs3pr r hld]
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs1pr r (by simp [h5])]
  have hs4m_s : ∀ a, s4.getMem a = s.getMem a := fun a => by
    dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs3m]
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
  have hs2m_s : ∀ a, s2.getMem a = s.getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m]
  obtain ⟨s5, kdm, cycdm, hkdm, hcycdm, hstDm, hs5pc, hs5_10, hs5_11, hs5_12, hs5pr, hs5m⟩ :=
    divmod144_spec hc.dm144 s4 hs4pc ly (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) (ans.extractLsb' 128 64)
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_10, hs2m_s, hm0])
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_11, hs2m_s, hm8])
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_12, hs2m_s, hm16])
      ((hs4pr_s .x13 (by decide)).trans h13) ((hs4pr_s .x14 (by decide)).trans h14) ((hs4pr_s .x15 (by decide)).trans h15)
  rw [hXeq] at hs5_10 hs5_11 hs5_12
  have hs5pc' : s5.pc = SG_PC_ht_sign + 0x148#64 := by rw [hs5pc, hs4_1]; decide
  have hs5pr_s : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s s5 :=
    (hs4pr_s.sgWeaken (by decide)).sgComp (hs5pr.sgWeaken (by decide))
  have hs5m_s : ∀ a, s5.getMem a = s.getMem a := fun a => (hs5m a).trans (hs4m_s a)
  have hstUpTo5 := (((hstPre.trans hjalLd).trans hstLd).trans hjalDm).trans hstDm
  -- 2. `82`: `bgeu a0, a7, grind_next`
  have hstB1 := symRun_reloc ghsGrindBr1Sym ghsIndepGrindBr1 (CodeAt.sub hc.hs 82 1 (by decide)) s5 hs5pc' (by trivial)
  set s6 := ghsGrindBr1Sym.res.st.toState s5 (ghsGrindBr1Sym.res.pc.eval s5 + ((SG_PC_ht_sign + 0x148#64) - 0x1000#64))
  have hs6pr : RegsPreserved [] s5 s6 := regsPreserved_of_sym ghsPresGrindBr1 s5 _
  have hs6m : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil ghsMemGrindBr1 s5 _
  set q := hWotsX144 ans / N_HTX ly
  set rk := hWotsX144 ans % N_HTX ly
  have hult_iff : (BitVec.ofNat 64 q).ult (BitVec.ofNat 64 (K_HIT_144 * htCarryT ly)) = decide (q < K_HIT_144 * htCarryT ly) := by
    simp only [BitVec.ult, bv_ofNat_toNat_of_lt hq64, bv_ofNat_toNat_of_lt hkt64]
  by_cases hqLt : q < K_HIT_144 * htCarryT ly
  · -- Branch 1 NOT taken -> `s6.pc = base + 0x14c` (`idx 83`)
    have hs6pc : s6.pc = SG_PC_ht_sign + 0x14c#64 := by
      simp only [s6, SymState.toState_pc, ghsGrindBr1Sym.res, E.eval, CmpOp.eval,
        hs5_10, (hs5pr_s .x17 (by decide)).trans h17, hult_iff, hqLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off SG_PC_ht_sign 0x148#64 0x1004#64 0x14c#64 (by decide)
    -- 3. `83..85`: `ld t1, 48(s11); remu t2, a0, t1; beq t2, s0, grind_hit`
    have hm48 : (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 48#64).toNat = RODATA_LO + 128 * ly + 48 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega
    have hs6_27 : s6.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) := (hs6pr .x27 (by simp)).trans ((hs5pr_s .x27 (by decide)).trans h27)
    have hstB2 := symRun_reloc ghsGrindBr2Sym ghsIndepGrindBr2 (CodeAt.sub hc.hs 83 3 (by decide)) s6 hs6pc
      (by simp only [Result.obligs, Oblig.all, ghsGrindBr2Sym.res, Oblig.holds, Addr.eval, E.eval, hs6_27]
          exact bgsAccessValid8 (by rw [hm48]; omega) (by rw [hm48]; omega))
    set s7 := ghsGrindBr2Sym.res.st.toState s6 (ghsGrindBr2Sym.res.pc.eval s6 + ((SG_PC_ht_sign + 0x14c#64) - 0x1000#64))
    have hs7pr : RegsPreserved [.x6, .x7] s6 s7 := regsPreserved_of_sym ghsPresGrindBr2 s6 _
    have hs7m : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil ghsMemGrindBr2 s6 _
    have hremEq : rv64_remu (BitVec.ofNat 64 q) (BitVec.ofNat 64 (htCarryT ly)) = BitVec.ofNat 64 (q % htCarryT ly) := by
      have hne0 : BitVec.ofNat 64 (htCarryT ly) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt hT64] at this; simp at this; omega
      apply BitVec.eq_of_toNat_eq
      rw [rv64_remu_toNat _ _ hne0, bv_ofNat_toNat_of_lt hq64, bv_ofNat_toNat_of_lt hT64,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt q hTpos) hT64)]
    have hs6_10 : s6.getReg .x10 = BitVec.ofNat 64 q := (hs6pr .x10 (by simp)).trans hs5_10
    have hs6_8  : s6.getReg .x8 = BitVec.ofNat 64 targetT := (hs6pr .x8 (by simp)).trans ((hs5pr_s .x8 (by decide)).trans h8)
    have hs6_T  : s6.getMem (DATA_BASE + BitVec.ofNat 64 (128 * ly) + 48#64) = BitVec.ofNat 64 (htCarryT ly) := by
      rw [hs6m, hs5m_s]; exact hmeta.2.2.2.2.2.2.1
    have hbeq : (BitVec.ofNat 64 (q % htCarryT ly) == BitVec.ofNat 64 targetT) = decide (q % htCarryT ly = targetT) := by
      by_cases he : q % htCarryT ly = targetT
      · simp [he]
      · rw [decide_eq_false he, beq_eq_false_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt q hTpos) hT64),
          bv_ofNat_toNat_of_lt (lt_trans htgt hT64)] at h1; exact he h1
    have hXlt : hWotsX144 ans < K_HIT_144 * htCarryT ly * N_HTX ly := (hWots_q_lt_iff ly _).mp hqLt
    refine ⟨_, _, s7, (hstUpTo5.trans hstB1).trans hstB2,
      by dsimp only [ghsGrindChkSym.res, ghsGrindBr1Sym.res, ghsGrindBr2Sym.res]; omega,
      by dsimp only [ghsGrindChkSym.res, ghsGrindBr1Sym.res, ghsGrindBr2Sym.res]; omega,
      ?_,
      (hs5pr_s.sgComp (hs6pr.sgWeaken (by decide))).sgComp (hs7pr.sgWeaken (by decide)),
      fun a => (hs7m a).trans ((hs6m a).trans (hs5m_s a))⟩
    by_cases hmod : q % htCarryT ly = targetT
    · have hdec : decodeHWotsTarget ly targetT ans = some (unrankWots ly rk) := by
        unfold decodeHWotsTarget decodeHWotsCarry; simp [hXlt, hmod, q, rk]
      rw [hdec]
      refine ⟨?_, rk, Nat.mod_lt _ (nHtx_pos ly), rfl,
        (hs7pr .x11 (by decide)).trans ((hs6pr .x11 (by simp)).trans hs5_11),
        (hs7pr .x12 (by decide)).trans ((hs6pr .x12 (by simp)).trans hs5_12)⟩
      simp only [s7, SymState.toState_pc, ghsGrindBr2Sym.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
        hs6_10, hs6_8, hs6_27, hs6_T, hremEq, hmod, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_off SG_PC_ht_sign 0x14c#64 0x101c#64 0x168#64 (by decide)
    · have hdec : decodeHWotsTarget ly targetT ans = none := by
        unfold decodeHWotsTarget decodeHWotsCarry; simp [hXlt, hmod, q]
      rw [hdec]
      simp only [s7, SymState.toState_pc, ghsGrindBr2Sym.res, E.eval, Addr.eval, BinOp.eval, CmpOp.eval,
        hs6_10, hs6_8, hs6_27, hs6_T, hremEq, hbeq, hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off SG_PC_ht_sign 0x14c#64 0x100c#64 0x158#64 (by decide)
  · -- Branch 1 TAKEN -> `s6.pc = base + 0x158` (`grind_next`)
    have hXge : ¬ (hWotsX144 ans < K_HIT_144 * htCarryT ly * N_HTX ly) := by
      rw [← hWots_q_lt_iff]; exact hqLt
    have hs6pc : s6.pc = SG_PC_ht_sign + 0x158#64 := by
      simp only [s6, SymState.toState_pc, ghsGrindBr1Sym.res, E.eval, CmpOp.eval,
        hs5_10, (hs5pr_s .x17 (by decide)).trans h17, hult_iff, hqLt, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off SG_PC_ht_sign 0x148#64 0x1010#64 0x158#64 (by decide)
    refine ⟨_, _, s6, hstUpTo5.trans hstB1,
      by dsimp only [ghsGrindChkSym.res, ghsGrindBr1Sym.res]; omega,
      by dsimp only [ghsGrindChkSym.res, ghsGrindBr1Sym.res]; omega,
      ?_,
      hs5pr_s.sgComp (hs6pr.sgWeaken (by decide)),
      fun a => (hs6m a).trans (hs5m_s a)⟩
    have hdec : decodeHWotsTarget ly targetT ans = none := by
      unfold decodeHWotsTarget decodeHWotsCarry; simp [hXge]
    rw [hdec]; exact hs6pc

/-- Grinding loop continuation starting at `grind_chk` (`+0x13c`) after `hQuery (wireHWots ... ctr)`
    returned `ans`, matching `searchLoopCont ... rem ctr ans` with `≤ 38 + 50 * rem` steps
    and `≤ 54 + (66 + ORACLE_QUERY_RISCV_CYCLES) * rem` cycles! -/
theorem ghs_grind_chk_spec {image : Image} (hc : GolfHtSignCode image)
    (ly tree lf targetT : Nat) (curL curR : Node)
    (hly : ly < 4) (hlf : lf < 1024) (htgt : targetT < htCarryT ly) :
    ∀ (rem ctr : Nat), ctr + rem + 1 = htMaxCtr ly →
      ∀ (ans : BitVec 256) (s : MachineState),
        s.pc = SG_PC_ht_sign + 0x13c#64 →
        RodataAt s →
        s.getReg .x8  = BitVec.ofNat 64 targetT →
        s.getReg .x9  = hWotsBaseHdr ly lf curL curR →
        s.getReg .x18 = BitVec.ofNat 64 ctr →
        s.getReg .x13 = BitVec.ofNat 64 (N_HTX ly % 2 ^ 64) →
        s.getReg .x14 = BitVec.ofNat 64 (N_HTX ly / 2 ^ 64) →
        s.getReg .x15 = BitVec.ofNat 64 (htBarrettM ly) →
        s.getReg .x16 = BitVec.ofNat 64 (htMaxCtr ly) →
        s.getReg .x17 = BitVec.ofNat 64 (K_HIT_144 * htCarryT ly) →
        s.getReg .x19 = 0x1000#64 →
        s.getReg .x20 = BitVec.ofNat 64 ly →
        s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly) →
        HWotsHbufTail s tree curL curR →
        s.getMem ADDR_HOUT = ans.extractLsb' 0 64 →
        s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
        s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 →
        SimRun image s
          (searchLoopCont (fun c => wireHWots ly tree lf c curL curR) (decodeHWotsTarget ly targetT) rem ctr ans)
          (40 + rem * 50)
          (fun t res c =>
            RegsPreserved hsGrindClob s t ∧
            MemEqOutside hsGrindMemRange s t ∧
            (match res with
             | some (cHit, wdigs) =>
               t.pc = SG_PC_ht_sign + 0x168#64 ∧
               cHit < htMaxCtr ly ∧
               t.getReg .x18 = BitVec.ofNat 64 cHit ∧
               ∃ rk < N_HTX ly, unrankWots ly rk = wdigs ∧
                 t.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) ∧
                 t.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)
             | none =>
               t.pc = SG_PC_ht_sign + 0x270#64 ∧
               t.getReg .x10 = BitVec.ofNat 64 ly) ∧
            c.steps ≤ 40 + rem * 50 ∧
            c.cycles ≤ 56 + rem * (66 + ORACLE_QUERY_RISCV_CYCLES)) := by
  have hmcLt : htMaxCtr ly < 2 ^ 24 := hWots_maxCtr_lt ly hly
  have hmc64 : htMaxCtr ly < 2 ^ 64 := lt_trans hmcLt (by decide)
  have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  intro rem
  induction rem with
  | zero =>
    intro ctr hsum ans s hpc hro h8 h9 h18 h13 h14 h15 h16 h17 h19 h20 h27 htail hm0 hm8 hm16
    obtain ⟨st1, cyc1, s1, hst1, hst1le, hcyc1le, hres1, hs1pr, hs1m⟩ :=
      ghs_grind_chk_once hc ly targetT ans hly htgt s hpc hro h8 h13 h14 h15 h17 h19 h27 hm0 hm8 hm16
    unfold searchLoopCont
    cases hdec : decodeHWotsTarget ly targetT ans with
    | some wdigs =>
      rw [hdec] at hres1
      obtain ⟨hs1pc, rk, hrkLt, hrkEq, hs1_11, hs1_12⟩ := hres1
      refine (SimRun.of_steps_val (some (ctr, wdigs)) hst1).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hs1pr.sgWeaken (by decide), fun a _ => hs1m a,
        ⟨hs1pc, by omega, (hs1pr .x18 (by decide)).trans h18, rk, hrkLt, hrkEq, hs1_11, hs1_12⟩,
        by dsimp only; omega, by dsimp only; rw [hO]; omega⟩
    | none =>
      rw [hdec] at hres1
      -- `86..87`: `addi s2, s2, 1; bltu s2, a6, grind_loop` (NOT taken since ctr + 1 = maxCtr!)
      have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 ctr := (hs1pr .x18 (by decide)).trans h18
      have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (htMaxCtr ly) := (hs1pr .x16 (by decide)).trans h16
      have hinc : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (htMaxCtr ly) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hultF : (BitVec.ofNat 64 (htMaxCtr ly)).ult (BitVec.ofNat 64 (htMaxCtr ly)) = false := by
        simp [BitVec.ult]
      have hstNxt := symRun_reloc ghsGrindNxtSym ghsIndepGrindNxt (CodeAt.sub hc.hs 86 2 (by decide)) s1 hres1 (by trivial)
      set s2 := ghsGrindNxtSym.res.st.toState s1 (ghsGrindNxtSym.res.pc.eval s1 + ((SG_PC_ht_sign + 0x158#64) - 0x1000#64))
      have hs2pc : s2.pc = SG_PC_ht_sign + 0x160#64 := by
        simp only [s2, SymState.toState_pc, ghsGrindNxtSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_18, hs1_16, hinc, hultF, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off SG_PC_ht_sign 0x158#64 0x1008#64 0x160#64 (by decide)
      have hs2pr : RegsPreserved [.x18] s1 s2 := regsPreserved_of_sym ghsPresGrindNxt s1 _
      have hs2m : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil ghsMemGrindNxt s1 _
      -- `88`: `addi a0, s4, 0` + `89`: `j hs_ret`
      have hstFl := symRun_reloc ghsGrindFlSym ghsIndepGrindFl (CodeAt.sub hc.hs 88 1 (by decide)) s2 hs2pc (by trivial)
      set s3 := ghsGrindFlSym.res.st.toState s2 (ghsGrindFlSym.res.pc.eval s2 + ((SG_PC_ht_sign + 0x160#64) - 0x1000#64))
      have hs3pc : s3.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 89) := by
        rw [SymState.toState_pc]; dsimp only [ghsGrindFlSym.res, E.eval]
        exact bv_reloc_off SG_PC_ht_sign 0x160#64 0x1004#64 (BitVec.ofNat 64 (4 * 89)) (by decide)
      have hj := hts_j hc.hs 89 0x10c0006f#32 0x10c#21 rfl rfl s3 hs3pc
      have hs3pr : RegsPreserved [.x10] s2 s3 := regsPreserved_of_sym ghsPresGrindFl s2 _
      have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil ghsMemGrindFl s2 _
      have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 ly := by
        simp only [s3, SymState.toState_getReg, ghsGrindFlSym.res, RegFile.get, E.eval,
          hs2pr .x20 (by decide), hs1pr .x20 (by decide), h20]
      change SimRun image s (pure none) _ _
      refine (SimRun.of_steps_val none (((hst1.trans hstNxt).trans hstFl).trans hj)).conseq
        (by dsimp only [ghsGrindNxtSym.res, ghsGrindFlSym.res]; omega) ?_
      rintro t' _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨((hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))).sgComp
          (fun r hr => by rw [MachineState.getReg_setPC]; exact hs3pr r (by revert hr; cases r <;> decide)),
        fun a _ => by rw [MachineState.getMem_setPC, hs3m, hs2m, hs1m],
        ⟨by dsimp only [MachineState.setPC]; rw [hs3pc]; decide, by rw [MachineState.getReg_setPC, hs3_10]⟩,
        by dsimp only [ghsGrindNxtSym.res, ghsGrindFlSym.res]; omega,
        by dsimp only [ghsGrindNxtSym.res, ghsGrindFlSym.res]; omega⟩
  | succ rem' ih =>
    intro ctr hsum ans s hpc hro h8 h9 h18 h13 h14 h15 h16 h17 h19 h20 h27 htail hm0 hm8 hm16
    obtain ⟨st1, cyc1, s1, hst1, hst1le, hcyc1le, hres1, hs1pr, hs1m⟩ :=
      ghs_grind_chk_once hc ly targetT ans hly htgt s hpc hro h8 h13 h14 h15 h17 h19 h27 hm0 hm8 hm16
    unfold searchLoopCont
    cases hdec : decodeHWotsTarget ly targetT ans with
    | some wdigs =>
      rw [hdec] at hres1
      obtain ⟨hs1pc, rk, hrkLt, hrkEq, hs1_11, hs1_12⟩ := hres1
      refine (SimRun.of_steps_val (some (ctr, wdigs)) hst1).conseq (by omega) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hs1pr.sgWeaken (by decide), fun a _ => hs1m a,
        ⟨hs1pc, by omega, (hs1pr .x18 (by decide)).trans h18, rk, hrkLt, hrkEq, hs1_11, hs1_12⟩,
        by dsimp only; omega, by dsimp only; rw [hO]; omega⟩
    | none =>
      rw [hdec] at hres1
      -- `86..87`: `addi s2, s2, 1; bltu s2, a6, grind_loop` (TAKEN since ctr + 1 < maxCtr!)
      have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 ctr := (hs1pr .x18 (by decide)).trans h18
      have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (htMaxCtr ly) := (hs1pr .x16 (by decide)).trans h16
      have hinc : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (ctr + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hult : (BitVec.ofNat 64 (ctr + 1)).ult (BitVec.ofNat 64 (htMaxCtr ly)) = true := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ctr + 1 < 2 ^ 64),
          bv_ofNat_toNat_of_lt hmc64, decide_eq_true_eq]; omega
      have hstNxt := symRun_reloc ghsGrindNxtSym ghsIndepGrindNxt (CodeAt.sub hc.hs 86 2 (by decide)) s1 hres1 (by trivial)
      set s2 := ghsGrindNxtSym.res.st.toState s1 (ghsGrindNxtSym.res.pc.eval s1 + ((SG_PC_ht_sign + 0x158#64) - 0x1000#64))
      have hs2pc : s2.pc = SG_PC_ht_sign + 0x128#64 := by
        simp only [s2, SymState.toState_pc, ghsGrindNxtSym.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_18, hs1_16, hinc, hult, ↓reduceIte]
        exact bv_reloc_off SG_PC_ht_sign 0x158#64 0xfd0#64 0x128#64 (by decide)
      have hs2pr : RegsPreserved [.x18] s1 s2 := regsPreserved_of_sym ghsPresGrindNxt s1 _
      have hs2m : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil ghsMemGrindNxt s1 _
      have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 (ctr + 1) := by
        simp only [s2, SymState.toState_getReg, ghsGrindNxtSym.res, RegFile.get, E.eval, BinOp.eval, hs1_18, hinc]
      have hs2_9  : s2.getReg .x9  = hWotsBaseHdr ly lf curL curR := (hs2pr .x9 (by decide)).trans ((hs1pr .x9 (by decide)).trans h9)
      have hs2_19 : s2.getReg .x19 = 0x1000#64 := (hs2pr .x19 (by decide)).trans ((hs1pr .x19 (by decide)).trans h19)
      -- `74..77`: `slli t0, s2, 24; or t0, s1, t0; sd t0, 0(s3); mv t1, s3` + `78`: `jal ra, 0x1370`
      have hstLp := symRun_reloc ghsGrindLpSym ghsIndepGrindLp (CodeAt.sub hc.hs 74 4 (by decide)) s2 hs2pc
        (by simp only [Result.obligs, Oblig.all, ghsGrindLpSym.res, Oblig.holds, Addr.eval, E.eval, hs2_19, BitVec.add_zero]; decide)
      set s3 := ghsGrindLpSym.res.st.toState s2 (ghsGrindLpSym.res.pc.eval s2 + ((SG_PC_ht_sign + 0x128#64) - 0x1000#64))
      have hs3pc : s3.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 78) := by
        rw [SymState.toState_pc]; dsimp only [ghsGrindLpSym.res, E.eval]
        exact bv_reloc_off SG_PC_ht_sign 0x128#64 0x1010#64 (BitVec.ofNat 64 (4 * 78)) (by decide)
      have hs3pr : RegsPreserved [.x5, .x6] s2 s3 := regsPreserved_of_sym ghsPresGrindLp s2 _
      have hs3m : MemEqOutside [(0x1000, 0x1008)] s2 s3 := by
        apply SymState.memEqOutside; intro kv hkv a ha
        have h0 := ha (0x1000, 0x1008) (List.mem_cons_self ..)
        dsimp only [ghsGrindLpSym.res] at hkv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval] at this
        rw [hs2_19, BitVec.add_zero] at this; simp at this; omega
      have hs3_m0 : s3.getMem ADDR_HBUF = hWotsBaseHdr ly lf curL curR ||| (BitVec.ofNat 64 (ctr + 1) <<< 24) := by
        rw [SymState.toState_getMem]; dsimp only [ghsGrindLpSym.res, memEval]
        rw [if_pos (by simp only [Addr.eval, E.eval, hs2_19, BitVec.add_zero, ADDR_HBUF])]
        simp only [E.eval, BinOp.eval, hs2_9, hs2_18]; rfl
      have hjalEc := sg_jal hc.hs 78 0xd34fe0ef#32 0x1fe534#21 rfl rfl s3 hs3pc
      set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1fe534#21)
      have hs4pc : s4.pc = SG_PC_hash_merge_m + 52#64 := by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide
      have hs4_1 : s4.getReg .x1 = SG_PC_ht_sign + 0x13c#64 := by
        dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide
      have hs4_6 : s4.getReg .x6 = ADDR_HBUF := by
        dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        simp only [s3, SymState.toState_getReg, ghsGrindLpSym.res, RegFile.get, E.eval, hs2_19, ADDR_HBUF]
      have hs4m_s3 : ∀ a, s4.getMem a = s3.getMem a := fun a => by
        dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs4m_s : MemEqOutside [(0x1000, 0x1008)] s s4 := fun a ha => by
        rw [hs4m_s3, hs3m a ha, hs2m, hs1m]
      have hs4tail : HWotsHbufTail s4 tree curL curR :=
        ⟨(hs4m_s _ (by simp [ADDR_HBUF])).trans htail.1,
         (hs4m_s _ (by simp [ADDR_HBUF])).trans htail.2.1,
         (hs4m_s _ (by simp [ADDR_HBUF])).trans htail.2.2.1,
         (hs4m_s _ (by simp [ADDR_HBUF])).trans htail.2.2.2.1,
         (hs4m_s _ (by simp [ADDR_HBUF])).trans htail.2.2.2.2.1,
         (hs4m_s _ (by simp [ADDR_HBUF])).trans htail.2.2.2.2.2.1,
         (hs4m_s _ (by simp [ADDR_HBUF])).trans htail.2.2.2.2.2.2⟩
      have hpr_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29, .x30, .x31] s s4 :=
        (((hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))).sgComp (hs3pr.sgWeaken (by decide))).sgComp
          (fun r hr => by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by revert hr; cases r <;> decide)])
      -- Execute `0x1370` (`hQuery (wireHWots ... (ctr + 1))`) and bind into `ih`!
      rw [searchLoop_succ_eq]
      have hecRun := SimRun.steps_then (((hst1.trans hstNxt).trans hstLp).trans hjalEc)
        (ghs_hashMergeM_ecall_spec hc.htl.hmm s4 hs4pc ly tree lf (ctr + 1) curL curR hly hlf (by omega)
          hs4_6 ((hs4m_s3 _).trans hs3_m0) hs4tail)
      have hbind := hecRun.bind
        (ideal₂ := searchLoopCont (fun c => wireHWots ly tree lf c curL curR) (decodeHWotsTarget ly targetT) rem' (ctr + 1))
        (m₂ := 40 + rem' * 50)
        (P₂ := fun _ _ _ t res c2 =>
          RegsPreserved hsGrindClob s t ∧ MemEqOutside hsGrindMemRange s t ∧
          (match res with
           | some (cHit, wdigs) => t.pc = SG_PC_ht_sign + 0x168#64 ∧ cHit < htMaxCtr ly ∧
               t.getReg .x18 = BitVec.ofNat 64 cHit ∧
               ∃ rk < N_HTX ly, unrankWots ly rk = wdigs ∧
                 t.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)
           | none => t.pc = SG_PC_ht_sign + 0x270#64 ∧ t.getReg .x10 = BitVec.ofNat 64 ly) ∧
          c2.steps ≤ 40 + rem' * 50 ∧ c2.cycles ≤ 56 + rem' * (66 + ORACLE_QUERY_RISCV_CYCLES))
        (fun s5 ans' _ hP5 _ => by
          obtain ⟨c5, ⟨hs5pc, hs5m0, hs5m8, hs5m16, _, hs5pr, hs5m, _⟩, _, rfl⟩ := hP5
          have hs5pc' : s5.pc = SG_PC_ht_sign + 0x13c#64 := by rw [hs5pc, hs4_1]; decide
          have hpr_s_s5 : RegsPreserved hsGrindClob s s5 :=
            (hpr_s_s4.sgWeaken (by decide)).sgComp (hs5pr.sgWeaken (by decide))
          have hm_s_s5 : MemEqOutside hsGrindMemRange s s5 := fun a ha => by
            rw [hs5m a (fun r hr => by simp at hr; subst hr; exact ha (0x1040, 0x1060) (by simp [hsGrindMemRange])),
              hs4m_s a (fun r hr => by simp at hr; subst hr; exact ha (0x1000, 0x1008) (by simp [hsGrindMemRange]))]
          have hs5ro : RodataAt s5 := hro.of_memEqOutside hm_s_s5 (fun r hr => by
            simp only [hsGrindMemRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (unfold RODATA_LO; omega))
          have hs5tail : HWotsHbufTail s5 tree curL curR :=
            ⟨(hs5m _ (by simp [ADDR_HBUF])).trans hs4tail.1,
             (hs5m _ (by simp [ADDR_HBUF])).trans hs4tail.2.1,
             (hs5m _ (by simp [ADDR_HBUF])).trans hs4tail.2.2.1,
             (hs5m _ (by simp [ADDR_HBUF])).trans hs4tail.2.2.2.1,
             (hs5m _ (by simp [ADDR_HBUF])).trans hs4tail.2.2.2.2.1,
             (hs5m _ (by simp [ADDR_HBUF])).trans hs4tail.2.2.2.2.2.1,
             (hs5m _ (by simp [ADDR_HBUF])).trans hs4tail.2.2.2.2.2.2⟩
          have hs5_18 : s5.getReg .x18 = BitVec.ofNat 64 (ctr + 1) := by
            rw [hs5pr .x18 (by decide)]; dsimp only [s4]
            rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3pr .x18 (by decide), hs2_18]
          have hpr45 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x18, .x28, .x29, .x30, .x31] s s5 :=
            hpr_s_s4.sgComp (hs5pr.sgWeaken (by decide))
          have hrec := ih (ctr + 1) (by omega) ans' s5 hs5pc' hs5ro
            ((hpr45 .x8 (by decide)).trans h8) ((hpr45 .x9 (by decide)).trans h9) hs5_18
            ((hpr45 .x13 (by decide)).trans h13) ((hpr45 .x14 (by decide)).trans h14)
            ((hpr45 .x15 (by decide)).trans h15) ((hpr45 .x16 (by decide)).trans h16)
            ((hpr45 .x17 (by decide)).trans h17) ((hpr45 .x19 (by decide)).trans h19)
            ((hpr45 .x20 (by decide)).trans h20) ((hpr45 .x27 (by decide)).trans h27)
            hs5tail hs5m0 hs5m8 hs5m16
          refine hrec.conseq le_rfl ?_
          rintro t res c ⟨htpr, htm, hmatch, hstR, hcycR⟩ _
          exact ⟨hpr_s_s5.sgComp htpr, hm_s_s5.trans htm, hmatch, hstR, hcycR⟩)
      refine hbind.conseq (by dsimp only [ghsGrindNxtSym.res, ghsGrindLpSym.res]; omega) ?_
      rintro t res c ⟨_, ans', c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
        ⟨hpr, hm, hmatch, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨hpr, hm, hmatch,
        by dsimp only [ExecCost.add, ghsGrindNxtSym.res, ghsGrindLpSym.res] at *; omega,
        by dsimp only [ExecCost.add, ghsGrindNxtSym.res, ghsGrindLpSym.res] at *; rw [hO] at *; omega⟩

/-! ### Part 4: `ghs_grind_hit_spec` (`90..96`) -/

/-- Stores `ADDR_CTRS[ly] = ctr`, calls `unrank_wots_mitm(ly, rk)`, and branches to
    `do_l3` (`+0x184`) when `ly = 3` or `do_l012` (`+0x190`) when `ly < 3`. -/
theorem ghs_grind_hit_spec {image : Image} (hc : GolfHtSignCode image)
    (ly ctr rk : Nat) (sp176 : Word)
    (hly : ly < 4) (hrk : rk < N_HTX ly)
    (hsp8 : sp176.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp176.toNat) (hspHi : sp176.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x168#64)
    (hro : RodataAt s)
    (hdpA : Dp0TableAt s ADDR_DP0_A 11 43 419) (hdpB : Dp0TableAt s ADDR_DP0_B 11 53 471)
    (hcum : CumATableAt s)
    (hsp : s.getReg .x2 = sp176)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (rk % 2 ^ 64))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 ctr)
    (h19 : s.getReg .x19 = 0x1000#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) :
    let digs := unrankWots ly rk
    ∃ st cyc t,
      Steps image s st cyc t ∧
      st ≤ 50020 ∧ cyc ≤ 50020 ∧
      t.pc = (if ly = 3 then SG_PC_ht_sign + 0x184#64 else SG_PC_ht_sign + 0x190#64) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(sp176.toNat - 112, sp176.toNat), (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8), (0x1260, 0x1318)] s t ∧
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr ∧
      WotsDigsInMem t digs (htL ly) ∧
      t.getMem (ADDR_WOTS_DIGS + 168#64) = BitVec.ofNat 64 (wotsNat digs 21) ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly digs) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hctrEq : 0x1000#64 + (BitVec.ofNat 64 ly <<< 3) + 112#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * ly) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ADDR_CTRS, Nat.shiftLeft_eq]; omega
  have hctrN : (0x1000#64 + (BitVec.ofNat 64 ly <<< 3) + 112#64).toNat = 0x1070 + 8 * ly := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  -- 1. `90..93`: store `CTRS[ly]`, `mv a0, s4` + `94`: `jal ra, 0x1ea8`
  have hstPre := symRun_reloc ghsHitPreSym ghsIndepHitPre (CodeAt.sub hc.hs 90 4 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsHitPreSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h19, h20]
        exact bgsAccessValid8 (by rw [show (3#64 : Word).toNat % 64 = 3 from rfl, hctrN]; omega)
          (by rw [show (3#64 : Word).toNat % 64 = 3 from rfl, hctrN]; omega))
  set s1 := ghsHitPreSym.res.st.toState s (ghsHitPreSym.res.pc.eval s + ((SG_PC_ht_sign + 0x168#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 94) := by
    rw [SymState.toState_pc]; dsimp only [ghsHitPreSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x168#64 0x1010#64 (BitVec.ofNat 64 (4 * 94)) (by decide)
  have hs1pr : RegsPreserved [.x5, .x10] s s1 := regsPreserved_of_sym ghsPresHitPre s _
  have hs1m : MemEqOutside [(0x1070 + 8 * ly, 0x1070 + 8 * ly + 8)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha
    have h0 := ha (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8) (List.mem_cons_self ..)
    dsimp only [ghsHitPreSym.res] at hkv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval, BinOp.eval] at this
    rw [h19, h20, show (3#64 : Word).toNat % 64 = 3 from rfl, hctrN] at this; omega
  have hs1ctr : s1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)) = BitVec.ofNat 64 ctr := by
    rw [SymState.toState_getMem]; dsimp only [ghsHitPreSym.res, memEval]
    rw [if_pos (by simp only [Addr.eval, E.eval, BinOp.eval, h19, h20, show (3#64 : Word).toNat % 64 = 3 from rfl, hctrEq])]
    exact h18
  have hjal := sg_jal hc.hs 94 0x82cff0ef#32 0x1ff02c#21 rfl rfl s1 hs1pc
  set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1ff02c#21)
  have hs2pc : s2.pc = SG_PC_unrank_wots_mitm := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
  have hs2_1 : s2.getReg .x1 = SG_PC_ht_sign + 0x17c#64 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
  have hs2_2 : s2.getReg .x2 = sp176 := by
    dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x2 (by decide), hsp]
  have hs2m_s : MemEqOutside [(0x1070 + 8 * ly, 0x1070 + 8 * ly + 8)] s s2 := fun a ha => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1m a ha]
  have hrkMod : BitVec.ofNat 64 (rk % 2 ^ 64) = BitVec.ofNat 64 rk := by
    apply BitVec.eq_of_toNat_eq; simp
  -- 2. Call `unrankWotsMitM_spec`
  obtain ⟨stU, cycU, s3, hstU, hcycU, hs3pc, hs3pr, hs3m, hs3digs, hs3pad, hs3s1i⟩ :=
    unrankWotsMitM_spec hc.uwm hc.dm128 ly rk hly hrk s2 hs2pc
      (hro.of_memEqOutside hs2m_s (fun r hr => by simp at hr; subst hr; omega))
      (hdpA.of_memEqOutside hs2m_s (by decide) (by decide) (by simp [ADDR_DP0_A, MEMORY_BYTES])
        (fun r hr => by simp at hr; subst hr; simp [ADDR_DP0_A]; omega))
      (hdpB.of_memEqOutside hs2m_s (by decide) (by decide) (by simp [ADDR_DP0_B, MEMORY_BYTES])
        (fun r hr => by simp at hr; subst hr; simp [ADDR_DP0_B]; omega))
      (hcum.of_memEqOutside hs2m_s (fun r hr => by simp at hr; subst hr; omega))
      (by rw [hs2_2]; omega) (by rw [hs2_2]; omega) (by rw [hs2_2]; exact hsp8)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [s1, SymState.toState_getReg, ghsHitPreSym.res, RegFile.get, E.eval, h20])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x11 (by decide), ha1, hrkMod])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x12 (by decide), ha2])
  have hstUle : stU ≤ cycU := steps_le_cycles hstU
  have hs3pc' : s3.pc = SG_PC_ht_sign + 0x17c#64 := by rw [hs3pc, hs2_1]; decide
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 ly := by
    rw [hs3pr .x20 (by decide)]; dsimp only [s2]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1pr .x20 (by decide), h20]
  -- 3. `95..96`: `addi t0, zero, 3; bne s4, t0, do_l012`
  have hstBr := symRun_reloc ghsHitBrSym ghsIndepHitBr (CodeAt.sub hc.hs 95 2 (by decide)) s3 hs3pc' (by trivial)
  set s4 := ghsHitBrSym.res.st.toState s3 (ghsHitBrSym.res.pc.eval s3 + ((SG_PC_ht_sign + 0x17c#64) - 0x1000#64))
  have hs4pr : RegsPreserved [.x5] s3 s4 := regsPreserved_of_sym ghsPresHitBr s3 _
  have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil ghsMemHitBr s3 _
  have hctrOut : ∀ r ∈ [(sp176.toNat - 112, sp176.toNat), (0x1260, 0x1318)],
      (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat < r.1 ∨ r.2 ≤ (ADDR_CTRS + BitVec.ofNat 64 (8 * ly)).toNat := fun r hr => by
    rw [← hctrEq, hctrN]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
  refine ⟨_, _, s4, ((hstPre.trans hjal).trans hstU).trans hstBr,
    by dsimp only [ghsHitPreSym.res, ghsHitBrSym.res]; omega,
    by dsimp only [ghsHitPreSym.res, ghsHitBrSym.res]; omega,
    ?_,
    ?_,
    fun a ha => by
      rw [hs4m a, hs3m a (by
        rw [hs2_2]; intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha (sp176.toNat - 112, sp176.toNat) (by simp)
        · exact ha (0x1260, 0x1318) (by simp)),
        hs2m_s a (fun r hr => by simp at hr; subst hr; exact ha (0x1070 + 8 * ly, 0x1070 + 8 * ly + 8) (by simp))],
    by rw [hs4m, hs3m _ (by rw [hs2_2]; exact hctrOut)]; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs1ctr],
    fun c hc' => (hs4m _).trans (hs3digs c hc'),
    (hs4m _).trans hs3pad,
    (hs4m _).trans hs3s1i⟩
  · simp only [s4, SymState.toState_pc, ghsHitBrSym.res, E.eval, CmpOp.eval, hs3_20]
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  · have hpr02 : RegsPreserved callerClob s s2 := fun r hr => by
      have h1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
      have h510 : r ∉ [.x5, .x10] := fun h => by simp at h; rcases h with rfl | rfl <;> exact hr (by decide)
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs1pr r h510]
    exact (hpr02.sgComp hs3pr).sgComp (hs4pr.sgWeaken (by decide))

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignGrind
