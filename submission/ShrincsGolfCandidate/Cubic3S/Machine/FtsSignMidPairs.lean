import ShrincsGolfCandidate.Cubic3S.Machine.FtsSignTerm

/-!
# `Cubic3S` Sign `fts_sign_all` Middle Rows Refinement (`FtsSignMid.lean`)

Exact `SimRun` refinement for the 16 seedless `L = 3` middle rows (`s = 15..0`,
`ftsSignMidWords`, `302` insns at `0x1f50#64`..`0x2404#64`):
- `mdOwner_spec`: single middle owner `(s, who)` matching `ftsMidOwnerM` (`105` blocks).
- `mdRowGo_spec` / `mdRow_spec`: full row `who = 0 .. ftsRowWidth s - 1` matching `ftsMidRowM`.
- `ftsMidRows_spec`: all 16 rows `s = 15..0` (`7,240` owners, `760,200` blocks),
  leaving `top8` in `RCUR[0..7]` (`InMerkle`), `48` chain nodes in `NARR[7..54]` (`InChain`),
  and `x23 = path53 / 2^50`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.FtsSignMid

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire hiding mkQuery packWords unpackWord packWords_toNat unpackWord_packWords
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.RunChainInv
open ShrincsGolfCandidate.Cubic3S.Machine.FtsGuardOpt
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf
open ShrincsGolfCandidate.Cubic3S.Machine.FtsSignTerm

/-! ============================================================================
    SECTION 1: `ftsSignMidWords` (`0x1f50#64`, `302` insns) & Symbolic Blocks
    ============================================================================ -/

def ftsSignMidWords : List (BitVec 32) := [
  0xfd010113#32, 0x00f00293#32, 0x00513023#32, 0x000082b7#32, 0x00513423#32, 0x0000c2b7#32, 0x00513823#32, 0x00700293#32,
  0x02513023#32, 0x00013b03#32, 0x20000293#32, 0x00100313#32, 0x01636863#32, 0x04000293#32, 0x000b1463#32, 0x00800293#32,
  0x00513c23#32, 0x007bf413#32, 0x003bdb93#32, 0x1ffbf493#32, 0x000012b7#32, 0x28028293#32, 0x016282b3#32, 0x0002c283#32,
  0x00229293#32, 0x01000337#32, 0xd7030313#32, 0x006282b3#32, 0x0002e903#32, 0x00000993#32, 0x00000a13#32, 0x001a1a93#32,
  0x00399293#32, 0x0152e2b3#32, 0x1ff2f293#32, 0x00529293#32, 0x00813303#32, 0x006282b3#32, 0x0002b703#32, 0x0082b783#32,
  0x0102b803#32, 0x00144393#32, 0x0153c3b3#32, 0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x01095293#32, 0x0ff2f293#32,
  0x02013303#32, 0x00004537#32, 0x00350513#32, 0x008b1393#32, 0x00756533#32, 0x01099393#32, 0x00756533#32, 0x01aa9393#32,
  0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0xa59ff0ef#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32,
  0x001a8a93#32, 0x00399293#32, 0x0152e2b3#32, 0x1ff2f293#32, 0x00529293#32, 0x00813303#32, 0x006282b3#32, 0x0002b703#32,
  0x0082b783#32, 0x0102b803#32, 0x00144393#32, 0x0153c3b3#32, 0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x01095293#32,
  0x0ff2f293#32, 0x02013303#32, 0x00004537#32, 0x00350513#32, 0x008b1393#32, 0x00756533#32, 0x01099393#32, 0x00756533#32,
  0x01aa9393#32, 0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0x9d5ff0ef#32, 0x00070e13#32, 0x00078e93#32,
  0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x00004537#32, 0x00450513#32, 0x008b1293#32, 0x00556533#32,
  0x01899293#32, 0x00556533#32, 0x024a1293#32, 0x00556533#32, 0x00020593#32, 0xb74ff0ef#32, 0x07900513#32, 0x08600593#32,
  0xa70ff0ef#32, 0x005a1293#32, 0x00001337#32, 0x40030313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32,
  0x001a0a13#32, 0x00400293#32, 0xe85a6ae3#32, 0x00000a13#32, 0x001a1a93#32, 0x005a9293#32, 0x00001337#32, 0x40030313#32,
  0x006282b3#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00145393#32, 0x0013c393#32, 0x0153c3b3#32, 0x0099ce33#32,
  0x01c3e3b3#32, 0x0013b693#32, 0x00895293#32, 0x0ff2f293#32, 0x02013303#32, 0x00130313#32, 0x00002537#32, 0x00350513#32,
  0x008b1393#32, 0x00756533#32, 0x01099393#32, 0x00756533#32, 0x01aa9393#32, 0x00756533#32, 0x00020593#32, 0x00700613#32,
  0x00000893#32, 0x8e5ff0ef#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32, 0x001a8a93#32, 0x005a9293#32, 0x00001337#32,
  0x40030313#32, 0x006282b3#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00145393#32, 0x0013c393#32, 0x0153c3b3#32,
  0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x00895293#32, 0x0ff2f293#32, 0x02013303#32, 0x00130313#32, 0x00002537#32,
  0x00350513#32, 0x008b1393#32, 0x00756533#32, 0x01099393#32, 0x00756533#32, 0x01aa9393#32, 0x00756533#32, 0x00020593#32,
  0x00700613#32, 0x00000893#32, 0x861ff0ef#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32,
  0x000d0813#32, 0x00002537#32, 0x00450513#32, 0x008b1293#32, 0x00556533#32, 0x01899293#32, 0x00556533#32, 0x024a1293#32,
  0x00556533#32, 0x00020593#32, 0xa00ff0ef#32, 0x07900513#32, 0x08600593#32, 0x8fcff0ef#32, 0x004a0293#32, 0x00529293#32,
  0x00001337#32, 0x40030313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32, 0x001a0a13#32, 0x00200293#32,
  0xe85a68e3#32, 0x000012b7#32, 0x48028293#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00245393#32, 0x0013c393#32,
  0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x0ff97293#32, 0x02013303#32, 0x00230313#32, 0x00300513#32, 0x008b1393#32,
  0x00756533#32, 0x01099393#32, 0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0xf90ff0ef#32, 0x00070c13#32,
  0x00078c93#32, 0x00080d13#32, 0x000012b7#32, 0x4a028293#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x00245393#32,
  0x0099ce33#32, 0x01c3e3b3#32, 0x0013b693#32, 0x0ff97293#32, 0x02013303#32, 0x00230313#32, 0x04000537#32, 0x00350513#32,
  0x008b1393#32, 0x00756533#32, 0x01099393#32, 0x00756533#32, 0x00020593#32, 0x00700613#32, 0x00000893#32, 0xf2cff0ef#32,
  0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x00400513#32, 0x008b1293#32,
  0x00556533#32, 0x01899293#32, 0x00556533#32, 0x00020593#32, 0x8d8ff0ef#32, 0x07900513#32, 0x08600593#32, 0x000b1463#32,
  0x07800513#32, 0xfcdfe0ef#32, 0x00599293#32, 0x01013303#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32,
  0x00198993#32, 0x01813283#32, 0xbe59e8e3#32, 0x00813283#32, 0x01013303#32, 0x00613423#32, 0x00513823#32, 0x02013283#32,
  0x00328293#32, 0x02513023#32, 0xfffb0b13#32, 0x01613023#32, 0xb60b5ae3#32, 0x03010113#32
]

section
set_option maxRecDepth 200000

private theorem ftsSignMidWords_eq : ftsSignMidWords = (SG_CODE_fts_sign_all.drop 277).take 302 := rfl

private theorem ftsSignMidWords_len : ftsSignMidWords.length = 302 := rfl

private theorem sgCodeLenM : SG_CODE_fts_sign_all.length = 656 := rfl

theorem codeAt_ftsSignMid : CodeAt signImage 0x1f50#64 ftsSignMidWords := by
  have h := CodeAt.sub codeAt_SG_fts_sign_all 277 302 (by rw [sgCodeLenM]; omega)
  have hpc : SG_PC_fts_sign_all + BitVec.ofNat 64 (4 * 277) = 0x1f50#64 := rfl
  rwa [hpc, ← ftsSignMidWords_eq] at h

end

theorem md_code_sub {lo len : Nat} (hle : lo + len ≤ 302) :
    CodeAt signImage (BitVec.ofNat 64 (0x1f50 + 4 * lo)) ((ftsSignMidWords.drop lo).take len) := by
  have h := CodeAt.sub codeAt_ftsSignMid lo len (by rw [ftsSignMidWords_len]; omega)
  have hpc : (0x1f50#64 : Word) + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x1f50 + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (0x1f50#64 : Word).toNat = 0x1f50 from rfl,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  simpa [hpc] using h

private theorem md_jal_ra_at {lo : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : lo + 1 ≤ 302) (hw : (ftsSignMidWords.drop lo).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1f50 + 4 * lo)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := md_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

def mdRowClob : List Reg := [.x8, .x9, .x18, .x22, .x23] ++ tmClob

def mdBlkInit        : List (BitVec 32) := (ftsSignMidWords.drop 0).take 9
def mdBlkRowLd       : List (BitVec 32) := (ftsSignMidWords.drop 9).take 4
def mdBlkRowS1       : List (BitVec 32) := (ftsSignMidWords.drop 13).take 2
def mdBlkRowS0       : List (BitVec 32) := (ftsSignMidWords.drop 15).take 1
def mdBlkRowSetup1a  : List (BitVec 32) := (ftsSignMidWords.drop 16).take 1
def mdBlkRowSetup1b  : List (BitVec 32) := (ftsSignMidWords.drop 17).take 6
def mdBlkRowSetup2a  : List (BitVec 32) := (ftsSignMidWords.drop 24).take 4
def mdBlkRowSetup2b  : List (BitVec 32) := (ftsSignMidWords.drop 29).take 1
def mdBlkWhoInit     : List (BitVec 32) := (ftsSignMidWords.drop 30).take 1
private def mdBlkJ2LPre      : List (BitVec 32) := (ftsSignMidWords.drop 31).take 29
private def mdBlkJ2RPre      : List (BitVec 32) := (ftsSignMidWords.drop 61).take 32
private def mdBlkJ2PairPre   : List (BitVec 32) := (ftsSignMidWords.drop 94).take 15
private def mdBlkJ2HoutArgs  : List (BitVec 32) := (ftsSignMidWords.drop 110).take 2
private def mdBlkJ2StoreLoop : List (BitVec 32) := (ftsSignMidWords.drop 113).take 10
def mdBlkJ1Init      : List (BitVec 32) := (ftsSignMidWords.drop 123).take 1
private def mdBlkJ1LPre      : List (BitVec 32) := (ftsSignMidWords.drop 124).take 29
private def mdBlkJ1RPre      : List (BitVec 32) := (ftsSignMidWords.drop 154).take 32
private def mdBlkJ1PairPre   : List (BitVec 32) := (ftsSignMidWords.drop 187).take 15
private def mdBlkJ1HoutArgs  : List (BitVec 32) := (ftsSignMidWords.drop 203).take 2
private def mdBlkJ1StoreLoop : List (BitVec 32) := (ftsSignMidWords.drop 206).take 11
private def mdBlkJ0LPre      : List (BitVec 32) := (ftsSignMidWords.drop 217).take 21
private def mdBlkJ0RPre      : List (BitVec 32) := (ftsSignMidWords.drop 239).take 24
private def mdBlkJ0PairPre   : List (BitVec 32) := (ftsSignMidWords.drop 264).take 12
private def mdBlkJ0HoutArgs  : List (BitVec 32) := (ftsSignMidWords.drop 277).take 3
private def mdBlkJ0HoutS0    : List (BitVec 32) := (ftsSignMidWords.drop 280).take 1
private def mdBlkJ0StoreLoopA : List (BitVec 32) := (ftsSignMidWords.drop 282).take 7
private def mdBlkJ0StoreLoopB : List (BitVec 32) := (ftsSignMidWords.drop 289).take 2
def mdBlkRowNext     : List (BitVec 32) := (ftsSignMidWords.drop 291).take 10
def mdBlkMidDone     : List (BitVec 32) := (ftsSignMidWords.drop 301).take 1

set_option maxRecDepth 100000 in shrincs_block mdSymInit        := symRun {} mdBlkInit        0x1f50#64 12
set_option maxRecDepth 100000 in shrincs_block mdSymRowLd       := symRun {} mdBlkRowLd       0x1f74#64 6
set_option maxRecDepth 100000 in shrincs_block mdSymRowS1       := symRun {} mdBlkRowS1       0x1f84#64 4
set_option maxRecDepth 100000 in shrincs_block mdSymRowS0       := symRun {} mdBlkRowS0       0x1f8c#64 2
set_option maxRecDepth 100000 in shrincs_block mdSymRowSetup1a  := symRun {} mdBlkRowSetup1a  0x1f90#64 2
set_option maxRecDepth 100000 in shrincs_block mdSymRowSetup1b  := symRun {} mdBlkRowSetup1b  0x1f94#64 8
set_option maxRecDepth 100000 in shrincs_block mdSymRowSetup2a  := symRun {} mdBlkRowSetup2a  0x1fb0#64 6
set_option maxRecDepth 100000 in shrincs_block mdSymRowSetup2b  := symRun {} mdBlkRowSetup2b  0x1fc4#64 2
set_option maxRecDepth 100000 in shrincs_block mdSymWhoInit     := symRun {} mdBlkWhoInit     0x1fc8#64 2
set_option maxRecDepth 100000 in shrincs_block mdSymJ2LPre      := symRun {} mdBlkJ2LPre      0x1fcc#64 32
set_option maxRecDepth 100000 in shrincs_block mdSymJ2RPre      := symRun {} mdBlkJ2RPre      0x2044#64 36
set_option maxRecDepth 100000 in shrincs_block mdSymJ2PairPre   := symRun {} mdBlkJ2PairPre   0x20c8#64 18
set_option maxRecDepth 100000 in shrincs_block mdSymJ2HoutArgs  := symRun {} mdBlkJ2HoutArgs  0x2108#64 4
set_option maxRecDepth 100000 in shrincs_block mdSymJ2StoreLoop := symRun {} mdBlkJ2StoreLoop 0x2114#64 12
set_option maxRecDepth 100000 in shrincs_block mdSymJ1Init      := symRun {} mdBlkJ1Init      0x213c#64 2
set_option maxRecDepth 100000 in shrincs_block mdSymJ1LPre      := symRun {} mdBlkJ1LPre      0x2140#64 32
set_option maxRecDepth 100000 in shrincs_block mdSymJ1RPre      := symRun {} mdBlkJ1RPre      0x21b8#64 36
set_option maxRecDepth 100000 in shrincs_block mdSymJ1PairPre   := symRun {} mdBlkJ1PairPre   0x223c#64 18
set_option maxRecDepth 100000 in shrincs_block mdSymJ1HoutArgs  := symRun {} mdBlkJ1HoutArgs  0x227c#64 4
set_option maxRecDepth 100000 in shrincs_block mdSymJ1StoreLoop := symRun {} mdBlkJ1StoreLoop 0x2288#64 14
set_option maxRecDepth 100000 in shrincs_block mdSymJ0LPre      := symRun {} mdBlkJ0LPre      0x22b4#64 24
set_option maxRecDepth 100000 in shrincs_block mdSymJ0RPre      := symRun {} mdBlkJ0RPre      0x230c#64 28
set_option maxRecDepth 100000 in shrincs_block mdSymJ0PairPre   := symRun {} mdBlkJ0PairPre   0x2370#64 14
set_option maxRecDepth 100000 in shrincs_block mdSymJ0HoutArgs  := symRun {} mdBlkJ0HoutArgs  0x23a4#64 6
set_option maxRecDepth 100000 in shrincs_block mdSymJ0HoutS0    := symRun {} mdBlkJ0HoutS0    0x23b0#64 2
set_option maxRecDepth 100000 in shrincs_block mdSymJ0StoreLoopA := symRun {} mdBlkJ0StoreLoopA 0x23b8#64 9
set_option maxRecDepth 100000 in shrincs_block mdSymJ0StoreLoopB := symRun {} mdBlkJ0StoreLoopB 0x23d4#64 4
set_option maxRecDepth 100000 in shrincs_block mdSymRowNext     := symRun {} mdBlkRowNext     0x23dc#64 12
set_option maxRecDepth 100000 in shrincs_block mdSymMidDone     := symRun {} mdBlkMidDone     0x2404#64 2

theorem mdPresInit        : regFilePreserved [.x2, .x5] mdSymInit.res.st.regs         = true := rfl
theorem mdPresRowLd       : regFilePreserved [.x5, .x6, .x22] mdSymRowLd.res.st.regs  = true := rfl
theorem mdPresRowS1       : regFilePreserved [.x5, .x6, .x22] mdSymRowS1.res.st.regs  = true := rfl
theorem mdPresRowS0       : regFilePreserved [.x5, .x6, .x22] mdSymRowS0.res.st.regs  = true := rfl
theorem mdPresRowSetup1a  : regFilePreserved [] mdSymRowSetup1a.res.st.regs           = true := rfl
theorem mdPresRowSetup1b  : regFilePreserved mdRowClob mdSymRowSetup1b.res.st.regs    = true := rfl
theorem mdNilRowSetup1b   : mdSymRowSetup1b.res.st.mem = [] := rfl
theorem mdPresRowSetup2a  : regFilePreserved [.x5, .x6] mdSymRowSetup2a.res.st.regs    = true := rfl
theorem mdPresRowSetup2b  : regFilePreserved [.x19] mdSymRowSetup2b.res.st.regs        = true := rfl
theorem mdPresWhoInit     : regFilePreserved tmPairClob mdSymWhoInit.res.st.regs      = true := rfl
private theorem mdPresJ2LPre      : regFilePreserved tmJ1InnerClob mdSymJ2LPre.res.st.regs    = true := rfl
private theorem mdPresJ2RPre      : regFilePreserved tmJ1InnerClob mdSymJ2RPre.res.st.regs    = true := rfl
private theorem mdPresJ2PairPre   : regFilePreserved tmInnerClob mdSymJ2PairPre.res.st.regs   = true := rfl
private theorem mdPresJ2HoutArgs  : regFilePreserved tmInnerClob mdSymJ2HoutArgs.res.st.regs  = true := rfl
private theorem mdPresJ2StoreLoop : regFilePreserved tmPairClob mdSymJ2StoreLoop.res.st.regs  = true := rfl
theorem mdPresJ1Init      : regFilePreserved tmPairClob mdSymJ1Init.res.st.regs       = true := rfl
private theorem mdPresJ1LPre      : regFilePreserved tmJ1InnerClob mdSymJ1LPre.res.st.regs    = true := rfl
private theorem mdPresJ1RPre      : regFilePreserved tmJ1InnerClob mdSymJ1RPre.res.st.regs    = true := rfl
private theorem mdPresJ1PairPre   : regFilePreserved tmInnerClob mdSymJ1PairPre.res.st.regs   = true := rfl
private theorem mdPresJ1HoutArgs  : regFilePreserved tmInnerClob mdSymJ1HoutArgs.res.st.regs  = true := rfl
private theorem mdPresJ1StoreLoop : regFilePreserved tmPairClob mdSymJ1StoreLoop.res.st.regs  = true := rfl
private theorem mdPresJ0LPre      : regFilePreserved tmInnerClob mdSymJ0LPre.res.st.regs      = true := rfl
private theorem mdPresJ0RPre      : regFilePreserved tmJ1InnerClob mdSymJ0RPre.res.st.regs    = true := rfl
private theorem mdPresJ0PairPre   : regFilePreserved tmInnerClob mdSymJ0PairPre.res.st.regs   = true := rfl
private theorem mdPresJ0HoutArgs  : regFilePreserved tmInnerClob mdSymJ0HoutArgs.res.st.regs  = true := rfl
private theorem mdPresJ0HoutS0    : regFilePreserved tmInnerClob mdSymJ0HoutS0.res.st.regs    = true := rfl
private theorem mdPresJ0StoreLoopA : regFilePreserved tmClob mdSymJ0StoreLoopA.res.st.regs    = true := rfl
private theorem mdPresJ0StoreLoopB : regFilePreserved tmClob mdSymJ0StoreLoopB.res.st.regs    = true := rfl
private theorem mdNilJ0StoreLoopB  : mdSymJ0StoreLoopB.res.st.mem = [] := rfl
theorem mdPresRowNext     : regFilePreserved [.x5, .x6, .x22] mdSymRowNext.res.st.regs = true := rfl
theorem mdPresMidDone     : regFilePreserved [.x2] mdSymMidDone.res.st.regs           = true := rfl

theorem mdNilRowLd       : mdSymRowLd.res.st.mem       = [] := rfl
theorem mdNilRowS1       : mdSymRowS1.res.st.mem       = [] := rfl
theorem mdNilRowS0       : mdSymRowS0.res.st.mem       = [] := rfl
theorem mdNilRowSetup2a  : mdSymRowSetup2a.res.st.mem  = [] := rfl
theorem mdNilRowSetup2b  : mdSymRowSetup2b.res.st.mem  = [] := rfl
theorem mdNilWhoInit     : mdSymWhoInit.res.st.mem     = [] := rfl
private theorem mdNilJ2LPre      : mdSymJ2LPre.res.st.mem      = [] := rfl
private theorem mdNilJ2RPre      : mdSymJ2RPre.res.st.mem      = [] := rfl
private theorem mdNilJ2PairPre   : mdSymJ2PairPre.res.st.mem   = [] := rfl
private theorem mdNilJ2HoutArgs  : mdSymJ2HoutArgs.res.st.mem  = [] := rfl
theorem mdNilJ1Init      : mdSymJ1Init.res.st.mem      = [] := rfl
private theorem mdNilJ1LPre      : mdSymJ1LPre.res.st.mem      = [] := rfl
private theorem mdNilJ1RPre      : mdSymJ1RPre.res.st.mem      = [] := rfl
private theorem mdNilJ1PairPre   : mdSymJ1PairPre.res.st.mem   = [] := rfl
private theorem mdNilJ1HoutArgs  : mdSymJ1HoutArgs.res.st.mem  = [] := rfl
private theorem mdNilJ0LPre      : mdSymJ0LPre.res.st.mem      = [] := rfl
private theorem mdNilJ0RPre      : mdSymJ0RPre.res.st.mem      = [] := rfl
private theorem mdNilJ0PairPre   : mdSymJ0PairPre.res.st.mem   = [] := rfl
private theorem mdNilJ0HoutArgs  : mdSymJ0HoutArgs.res.st.mem  = [] := rfl
private theorem mdNilJ0HoutS0    : mdSymJ0HoutS0.res.st.mem    = [] := rfl
theorem mdNilMidDone     : mdSymMidDone.res.st.mem     = [] := rfl

/-! ============================================================================
    SECTION 2: Pure Middle-Row Specs (`rfl`-aligned with `Scheme.lean`) & Helpers
    ============================================================================ -/

def ftsMidOwnerM (pos s who : Nat) (src : List Node) (targetLeaf : Option Nat) (cw : Cw3) :
    OracleComp HashSpec (Node × Option (Node × Node × Node)) := do
  let save2 := targetLeaf.map fun tl => (tl ^^^ 1, cw 2)
  let save1 := targetLeaf.map fun tl => ((tl / 2) ^^^ 1, cw 1)
  let save0 := targetLeaf.map fun tl => ((tl / 4) ^^^ 1, cw 0)
  let c (k : Nat) : Node := src.getD ((who * 8 + k) % W_FULL) 0
  let (e0, s2a) ← ftsMergePairM pos s 2 who 0 PHYS_MID_2 false save2 (c 0) (c 1)
  let (e1, s2b) ← ftsMergePairM pos s 2 who 1 PHYS_MID_2 false save2 (c 2) (c 3)
  let (e2, s2c) ← ftsMergePairM pos s 2 who 2 PHYS_MID_2 false save2 (c 4) (c 5)
  let (e3, s2d) ← ftsMergePairM pos s 2 who 3 PHYS_MID_2 false save2 (c 6) (c 7)
  let (e4, s1a) ← ftsMergePairM pos s 1 who 0 PHYS_MID_1 false save1 e0 e1
  let (e5, s1b) ← ftsMergePairM pos s 1 who 1 PHYS_MID_1 false save1 e2 e3
  let (root, s0) ← ftsMergePairM pos s 0 who 0 PHYS_MID_0 (decide (s = 0)) save0 e4 e5
  let sv2 := ((s2a.or s2b).or s2c).or s2d
  let sv1 := s1a.or s1b
  match sv2, sv1, s0 with
  | some n2, some n1, some n0 => pure (root, some (n2, n1, n0))
  | _, _, _ => pure (root, none)

def ftsMidRowGo (pos s wS whoT leafT : Nat) (src : List Node) (cw : Cw3) :
    Nat → List Node → Node × Node × Node → OracleComp HashSpec (List Node × (Node × Node × Node))
  | 0, acc, saved => pure (acc.reverse, saved)
  | rem + 1, acc, saved => do
      let who := wS - (rem + 1)
      let (root, sv) ← ftsMidOwnerM pos s who src (if who = whoT then some leafT else none) cw
      let saved' := match sv with | some t => t | none => saved
      ftsMidRowGo pos s wS whoT leafT src cw rem (root :: acc) saved'

def ftsMidRowM (pos s whoT leafT : Nat) (src : List Node) (cw : Cw3) :
    OracleComp HashSpec (List Node × (Node × Node × Node)) :=
  ftsMidRowGo pos s (ftsRowWidth s) whoT leafT src cw (ftsRowWidth s) [] (0, 0, 0)

def ftsMidStep (path53 : Nat) (s : Nat) : Nat × Nat :=
  let curP := path53 / 2 ^ (2 + 3 * (15 - s))
  (curP % 8, (curP / 8) % W_FULL)

def ftsMidRowsLocalGo (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID) :
    Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | 0, src, saved => pure (src, saved)
  | rem + 1, src, saved => do
      let s := rem
      let (leafT, whoT) := ftsMidStep path53 s
      let cw := if hs : s < R_MID then decodeMidCw (midRanks ⟨s, hs⟩) else decodeMidCw ⟨0, by decide⟩
      let (dst, (n2, n1, n0)) ← ftsMidRowM pos s whoT leafT src cw
      ftsMidRowsLocalGo pos path53 midRanks rem dst (saved ++ [n2, n1, n0])

def rowBuf (useRcur : Bool) : Word := if useRcur then 0x8000#64 else 0xC000#64

def bufAddr (base : Word) (idx : Nat) : Word := base + BitVec.ofNat 64 (32 * idx)

def BufSlotAt (s : MachineState) (base : Word) (idx : Nat) (x : Node) : Prop :=
  NodeAt s (bufAddr base idx) x

def MidFrameAt (s : MachineState) (spM : Word) (rowS : Nat) (srcBase dstBase : Word)
    (wS narrBase : Nat) : Prop :=
  s.getMem spM = BitVec.ofNat 64 rowS ∧
  s.getMem (spM + 8#64) = srcBase ∧
  s.getMem (spM + 16#64) = dstBase ∧
  s.getMem (spM + 24#64) = BitVec.ofNat 64 wS ∧
  s.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase

def mdMemRanges (spT : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400, 0x1600),
   (0x20E0, 0x26E0), (0x8000, 0x10000), (spT.toNat - 96, spT.toNat)]

theorem rowBuf_toNat (b : Bool) : (rowBuf b).toNat = if b then 0x8000 else 0xC000 := by
  cases b <;> rfl

theorem bufAddr_rcur (idx : Nat) (hidx : idx < 512) :
    bufAddr (rowBuf true) idx = rcurAddr idx := by
  unfold bufAddr rowBuf rcurAddr; simp only [↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0x8000#64 : Word).toNat = 0x8000 from rfl,
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bufAddr_add_toNat (b : Bool) (idx off : Nat) (hidx : idx < 512) (hoff : off ≤ 24) :
    (bufAddr (rowBuf b) idx + BitVec.ofNat 64 off).toNat = (rowBuf b).toNat + 32 * idx + off := by
  unfold bufAddr
  have hb := rowBuf_toNat b
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rw [hb] <;>
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bufSlotAt_of_frame {s t : MachineState} {b : Bool} {idx : Nat} {x : Node}
    {rs : List (Nat × Nat)} (hs : BufSlotAt s (rowBuf b) idx x) (hm : MemEqOutside rs s t)
    (hd : ∀ rng ∈ rs, (rowBuf b).toNat + 32 * idx + 32 ≤ rng.1 ∨ rng.2 ≤ (rowBuf b).toNat + 32 * idx)
    (hidx : idx < 512) :
    BufSlotAt t (rowBuf b) idx x := by
  have hdisj : ∀ off ≤ 24, ∀ rng ∈ rs,
      (bufAddr (rowBuf b) idx + BitVec.ofNat 64 off).toNat < rng.1 ∨
      rng.2 ≤ (bufAddr (rowBuf b) idx + BitVec.ofNat 64 off).toNat := by
    intro off hoff rng hr
    rw [bufAddr_add_toNat b idx off hidx hoff]
    rcases hd rng hr with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact nodeAt_of_frame hs hm
    (by simpa [BitVec.add_zero] using hdisj 0 (by decide))
    (hdisj 8 (by decide)) (hdisj 16 (by decide))

theorem midFrameAt_of_frame {s t : MachineState} {spM : Word} {rowS : Nat}
    {srcBase dstBase : Word} {wS narrBase : Nat} {rs : List (Nat × Nat)}
    (hf : MidFrameAt s spM rowS srcBase dstBase wS narrBase) (hm : MemEqOutside rs s t)
    (hspLo : 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 < 2 ^ 64)
    (hd : ∀ rng ∈ rs, spM.toNat + 48 ≤ rng.1 ∨ rng.2 ≤ spM.toNat) :
    MidFrameAt t spM rowS srcBase dstBase wS narrBase := by
  have hdisj : ∀ off ≤ 40, ∀ rng ∈ rs,
      (spM + BitVec.ofNat 64 off).toNat < rng.1 ∨ rng.2 ≤ (spM + BitVec.ofNat 64 off).toNat := by
    intro off hoff rng hr
    have ha : (spM + BitVec.ofNat 64 off).toNat = spM.toNat + off := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha]; rcases hd rng hr with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm _ (by simpa [BitVec.add_zero] using hdisj 0 (by decide))]; exact hf.1
  · rw [hm _ (hdisj 8 (by decide))]; exact hf.2.1
  · rw [hm _ (hdisj 16 (by decide))]; exact hf.2.2.1
  · rw [hm _ (hdisj 24 (by decide))]; exact hf.2.2.2.1
  · rw [hm _ (hdisj 32 (by decide))]; exact hf.2.2.2.2

private theorem bv_and_not1_even_m {n : Nat} (heven : n % 2 = 0) :
    BitVec.ofNat 64 n &&& ~~~1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (~~~1#64 : Word).toNat = 2 ^ 64 - 2 from rfl]
  have hlt : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hsub : 2 ^ 64 - 2 = 2 * (2 ^ 63 - 1) := by decide
  have hm : (n % 2 ^ 64) % 2 = 0 := by omega
  have h2 : n % 2 ^ 64 = 2 * ((n % 2 ^ 64) / 2) := by omega
  rw [BitVec.toNat_ofNat, hsub, h2]
  have hlt63 : (n % 2 ^ 64) / 2 < 2 ^ 63 := by omega
  have hland : (2 * ((n % 2 ^ 64) / 2)) &&& (2 * (2 ^ 63 - 1)) =
      2 * (((n % 2 ^ 64) / 2) &&& (2 ^ 63 - 1)) := by
    rw [show 2 * ((n % 2 ^ 64) / 2) = ((n % 2 ^ 64) / 2) <<< 1 by rw [Nat.shiftLeft_eq]; omega,
        show 2 * (2 ^ 63 - 1) = (2 ^ 63 - 1) <<< 1 by decide,
        show 2 * (((n % 2 ^ 64) / 2) &&& (2 ^ 63 - 1)) = (((n % 2 ^ 64) / 2) &&& (2 ^ 63 - 1)) <<< 1 by rw [Nat.shiftLeft_eq]; omega,
        Nat.shiftLeft_and_distrib]
  rw [hland, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt63]

private theorem bv_or_right_comm_m (a b c : Word) : (a ||| b) ||| c = (a ||| c) ||| b := by
  rw [BitVec.or_assoc, BitVec.or_comm b c, ← BitVec.or_assoc]

private theorem w0MidGuard_j2_bv (s who idx : Nat) (hs : s < 32) (hwho : who < 512) (hidx : idx < 8) :
    (((0x4003#64 ||| (BitVec.ofNat 64 s <<< 8)) ||| (BitVec.ofNat 64 who <<< 16)) |||
      (BitVec.ofNat 64 idx <<< 26)) = BitVec.ofNat 64 (w0FtsGuard s 2 who idx) := by
  have hbase : (0x4003#64 : Word) = BitVec.ofNat 64 TAG_FTS_GUARD ||| (BitVec.ofNat 64 2 <<< 13) := by decide
  rw [hbase, bv_or_right_comm_m _ (BitVec.ofNat 64 2 <<< 13) (BitVec.ofNat 64 s <<< 8)]
  exact w0FtsGuard_bv s 2 who idx hs (by decide) hwho hidx

private theorem w0MidGuard_j1_bv (s who idx : Nat) (hs : s < 32) (hwho : who < 512) (hidx : idx < 8) :
    (((0x2003#64 ||| (BitVec.ofNat 64 s <<< 8)) ||| (BitVec.ofNat 64 who <<< 16)) |||
      (BitVec.ofNat 64 idx <<< 26)) = BitVec.ofNat 64 (w0FtsGuard s 1 who idx) := by
  have hbase : (0x2003#64 : Word) = BitVec.ofNat 64 TAG_FTS_GUARD ||| (BitVec.ofNat 64 1 <<< 13) := by decide
  rw [hbase, bv_or_right_comm_m _ (BitVec.ofNat 64 1 <<< 13) (BitVec.ofNat 64 s <<< 8)]
  exact w0FtsGuard_bv s 1 who idx hs (by decide) hwho hidx

private theorem w0MidGuard_j0_0_bv (s who : Nat) (hs : s < 32) (hwho : who < 512) :
    ((3#64 ||| (BitVec.ofNat 64 s <<< 8)) ||| (BitVec.ofNat 64 who <<< 16)) =
    BitVec.ofNat 64 (w0FtsGuard s 0 who 0) := by
  have h := w0FtsGuard_bv s 0 who 0 hs (by decide) hwho (by decide)
  simpa [TAG_FTS_GUARD] using h

private theorem w0MidGuard_j0_1_bv (s who : Nat) (hs : s < 32) (hwho : who < 512) :
    ((0x4000003#64 ||| (BitVec.ofNat 64 s <<< 8)) ||| (BitVec.ofNat 64 who <<< 16)) =
    BitVec.ofNat 64 (w0FtsGuard s 0 who 1) := by
  have hbase : (0x4000003#64 : Word) = BitVec.ofNat 64 TAG_FTS_GUARD ||| (BitVec.ofNat 64 1 <<< 26) := by decide
  rw [hbase, bv_or_right_comm_m _ (BitVec.ofNat 64 1 <<< 26),
    bv_or_right_comm_m _ (BitVec.ofNat 64 1 <<< 26)]
  have h := w0FtsGuard_bv s 0 who 1 hs (by decide) hwho (by decide)
  simpa [TAG_FTS_GUARD] using h

private theorem w0MidNode_j2_bv (s who pidx : Nat) (hs : s < 32) (hwho : who < 512) (hpidx : pidx < 4) :
    (((0x4004#64 ||| (BitVec.ofNat 64 s <<< 8)) ||| (BitVec.ofNat 64 who <<< 24)) |||
      (BitVec.ofNat 64 pidx <<< 36)) = BitVec.ofNat 64 (w0FtsNode s 2 who pidx) := by
  have hbase : (0x4004#64 : Word) = BitVec.ofNat 64 TAG_FTS_NODE ||| (BitVec.ofNat 64 2 <<< 13) := by decide
  rw [hbase, bv_or_right_comm_m _ (BitVec.ofNat 64 2 <<< 13) (BitVec.ofNat 64 s <<< 8)]
  exact w0FtsNode_bv s 2 who pidx hs (by decide) hwho hpidx

private theorem w0MidNode_j1_bv (s who pidx : Nat) (hs : s < 32) (hwho : who < 512) (hpidx : pidx < 4) :
    (((0x2004#64 ||| (BitVec.ofNat 64 s <<< 8)) ||| (BitVec.ofNat 64 who <<< 24)) |||
      (BitVec.ofNat 64 pidx <<< 36)) = BitVec.ofNat 64 (w0FtsNode s 1 who pidx) := by
  have hbase : (0x2004#64 : Word) = BitVec.ofNat 64 TAG_FTS_NODE ||| (BitVec.ofNat 64 1 <<< 13) := by decide
  rw [hbase, bv_or_right_comm_m _ (BitVec.ofNat 64 1 <<< 13) (BitVec.ofNat 64 s <<< 8)]
  exact w0FtsNode_bv s 1 who pidx hs (by decide) hwho hpidx

private theorem w0MidNode_j0_bv (s who : Nat) (hs : s < 32) (hwho : who < 512) :
    ((4#64 ||| (BitVec.ofNat 64 s <<< 8)) ||| (BitVec.ofNat 64 who <<< 24)) =
    BitVec.ofNat 64 (w0FtsNode s 0 who 0) := by
  have h := w0FtsNode_bv s 0 who 0 hs (by decide) hwho (by decide)
  simpa [TAG_FTS_NODE] using h

private theorem bv_mid_src_addr (b : Bool) (who k off : Nat)
    (hwho : who < 512) (hk : k < 8) (hoff : off ≤ 16) :
    (((((BitVec.ofNat 64 who <<< 3) ||| BitVec.ofNat 64 k) &&& 0x1ff#64) <<< 5) + rowBuf b) +
      BitVec.ofNat 64 off =
    bufAddr (rowBuf b) ((who * 8 + k) % W_FULL) + BitVec.ofNat 64 off := by
  have hor : (BitVec.ofNat 64 who <<< 3) ||| BitVec.ofNat 64 k = BitVec.ofNat 64 (who * 8 + k) := by
    rw [BitVec.or_comm]
    have h := bv_or_shift_eq_add (a := k) (b := who) (k := 3) (by omega) (by decide) (by omega)
    simpa [Nat.mul_comm, Nat.add_comm] using h
  have hand : BitVec.ofNat 64 (who * 8 + k) &&& 0x1ff#64 = BitVec.ofNat 64 ((who * 8 + k) % W_FULL) := by
    have h := bv_and_mask_ofNat (x := who * 8 + k) (k := 9) (by omega) (mask := 0x1ff#64) (by decide) (by decide)
    simpa [W_FULL] using h
  rw [hor, hand]
  congr 1
  unfold bufAddr
  rw [BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hm : (who * 8 + k) % W_FULL < 512 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_mid_dst_addr (b : Bool) (who off : Nat) (hwho : who < 512) (hoff : off ≤ 16) :
    ((BitVec.ofNat 64 who <<< 5) + rowBuf b) + BitVec.ofNat 64 off =
    bufAddr (rowBuf b) who + BitVec.ofNat 64 off := by
  congr 1; unfold bufAddr; rw [BitVec.add_comm]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_mid_src_addr0 (b : Bool) (who k : Nat) (hwho : who < 512) (hk : k < 8) :
    ((((BitVec.ofNat 64 who <<< 3) ||| BitVec.ofNat 64 k) &&& 0x1ff#64) <<< 5) + rowBuf b =
    bufAddr (rowBuf b) ((who * 8 + k) % W_FULL) := by
  simpa [BitVec.add_zero] using bv_mid_src_addr b who k 0 hwho hk (by decide)

private theorem bv_mid_dst_addr0 (b : Bool) (who : Nat) (hwho : who < 512) :
    (BitVec.ofNat 64 who <<< 5) + rowBuf b = bufAddr (rowBuf b) who := by
  simpa [BitVec.add_zero] using bv_mid_dst_addr b who 0 hwho (by decide)

private theorem bv_ebuf_idx_off (idx off : Nat) (hidx : idx < 16) (hoff : off ≤ 16) :
    (BitVec.ofNat 64 idx <<< 5) + BitVec.ofNat 64 (5120 + off) =
    ebufAddr idx + BitVec.ofNat 64 off := by
  unfold ebufAddr; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx * 2 ^ 5 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 5120 + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x1400 + 32 * idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

private theorem pairQuery_eq_wireFtsNode (pos s j who pidx : Nat) (gl gr : Node) :
    pairQuery (w0FtsNode s j who pidx) pos gl gr = wireFtsNode pos s j who pidx gl gr := by
  unfold pairQuery wireFtsNode w0FtsNode
  apply mkQuery_congr; intro k _
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | hk <;> rfl

/-- Generic `hash_pair` + `hout_red` tail inside `ftsSignMidWords`. -/
private theorem mdMergeTail_spec
    (loHP loHR : Nat) (hle : loHR + 1 ≤ 302) (hlt : loHP + 1 ≤ loHR)
    (wHP : BitVec 32) (offHP : BitVec 21) (hwHP : (ftsSignMidWords.drop loHP).take 1 = [wHP])
    (hdHP : decodeInstruction wHP = some (.base (.JAL .x1 offHP)))
    (hpcHP : BitVec.ofNat 64 (0x1f50 + 4 * loHP) + signExtend21 offHP = SG_PC_hash_pair)
    (wHR : BitVec 32) (offHR : BitVec 21) (hwHR : (ftsSignMidWords.drop loHR).take 1 = [wHR])
    (hdHR : decodeInstruction wHR = some (.base (.JAL .x1 offHR)))
    (hpcHR : BitVec.ofNat 64 (0x1f50 + 4 * loHR) + signExtend21 offHR = SG_PC_hout_red)
    (isMerkle : Bool) (haSteps : Nat)
    (w0Base pos : Nat) (hw0 : w0Base < 2 ^ 40) (left right : Node)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1f50 + 4 * loHP))
    (hHA : ∀ u2 : MachineState, u2.pc = BitVec.ofNat 64 (0x1f50 + 4 * (loHP + 1)) →
      RegsPreserved tmInnerClob s u2 →
      ∃ u3 : MachineState, Steps signImage u2 haSteps haSteps u3 ∧
        u3.pc = BitVec.ofNat 64 (0x1f50 + 4 * loHR) ∧
        u3.getReg .x10 = (if isMerkle then 120#64 else 121#64) ∧
        u3.getReg .x11 = 134#64 ∧
        RegsPreserved tmInnerClob u2 u3 ∧ ∀ a, u3.getMem a = u2.getMem a)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 pos)
    (hl0 : s.getReg .x14 = nodeLo0 left) (hl1 : s.getReg .x15 = nodeLo1 left)
    (hl2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left))
    (hr0 : s.getReg .x28 = nodeLo0 right) (hr1 : s.getReg .x29 = nodeLo1 right)
    (hr2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit right)) :
    SimRun signImage s (HashSpec.query (pairQuery w0Base pos left right)) (37 + haSteps)
      (fun t ans c =>
        let out := if isMerkle then merkleNodeOf ans else chainNodeOf ans
        (t.pc = BitVec.ofNat 64 (0x1f50 + 4 * (loHR + 1)) ∧
         t.getReg .x14 = nodeLo0 out ∧
         t.getReg .x15 = nodeLo1 out ∧
         t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit out) ∧
         RegsPreserved tmInnerClob s t ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t) ∧
        c.steps ≤ 37 + haSteps ∧ c.cycles ≤ 39 + haSteps + ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  have hjal1 := md_jal_ra_at (lo := loHP) (w := wHP) (off := offHP) (by omega) hwHP hdHP s hpc
  set u1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offHP) with hu1
  have hu1pc : u1.pc = SG_PC_hash_pair := by
    change s.pc + signExtend21 offHP = SG_PC_hash_pair; rw [hpc, hpcHP]
  have hu1_reg : ∀ r, r ≠ .x1 → u1.getReg r = s.getReg r := fun r hr => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hret1 : (s.pc + 4#64) &&& ~~~1#64 = BitVec.ofNat 64 (0x1f50 + 4 * (loHP + 1)) := by
    rw [hpc]
    have h4 : BitVec.ofNat 64 (0x1f50 + 4 * loHP) + 4#64 = BitVec.ofNat 64 (0x1f50 + 4 * (loHP + 1)) := by
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h4]; exact bv_and_not1_even_m (by omega)
  have hhp := hashPair_spec Base.codeAt_hashPair_sign u1 hu1pc w0Base pos hw0 left right
    (by rw [hu1_reg .x10 (by decide), ha0]) (by rw [hu1_reg .x11 (by decide), ha1])
    (by rw [hu1_reg .x14 (by decide), hl0]) (by rw [hu1_reg .x15 (by decide), hl1])
    (by rw [hu1_reg .x16 (by decide), hl2]) (by rw [hu1_reg .x28 (by decide), hr0])
    (by rw [hu1_reg .x29 (by decide), hr1]) (by rw [hu1_reg .x30 (by decide), hr2])
  have hhp' : SimRun signImage s (HashSpec.query (pairQuery w0Base pos left right)) 21
      (fun u2 ans c =>
        (u2.pc = BitVec.ofNat 64 (0x1f50 + 4 * (loHP + 1)) ∧
         u2.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
         u2.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
         u2.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
         RegsPreserved tmInnerClob s u2 ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s u2) ∧
        c.steps ≤ 21 ∧ c.cycles ≤ 20 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
    refine (SimRun.steps_then hjal1 hhp).conseq (le_refl _) ?_
    rintro u2 ans c ⟨c', ⟨hu2pc, hm0, hm1, hm2, _, hregsHP, hmemHP, rfl⟩, _, rfl⟩ _
    have hu1p : RegsPreserved [.x1] s u1 := fun r hr => hu1_reg r (by intro h; subst h; simp at hr)
    have hhpSub : ∀ r, r ∈ hashPairClob → r ∈ tmInnerClob := by unfold hashPairClob tmInnerClob; decide
    have hregs02 : RegsPreserved tmInnerClob s u2 :=
      hu1p.trans hregsHP (by unfold tmInnerClob; decide) hhpSub
    have hu2pc' : u2.pc = BitVec.ofNat 64 (0x1f50 + 4 * (loHP + 1)) := by
      rw [hu2pc, hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; exact hret1
    refine ⟨⟨hu2pc', hm0, hm1, hm2, hregs02, fun a ha => ?_⟩,
      by simp [ExecCost.add], by simp [ExecCost.add]; omega, by simp [ExecCost.add], by simp [ExecCost.add]⟩
    rw [hmemHP a ha, hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  refine (simRun_bind_cost hhp' (m₂ := haSteps + 16) (y₂ := haSteps + 19) (b₂ := 0) (k₂ := 0)
    (Q := fun t ans =>
      let out := if isMerkle then merkleNodeOf ans else chainNodeOf ans
      t.pc = BitVec.ofNat 64 (0x1f50 + 4 * (loHR + 1)) ∧
      t.getReg .x14 = nodeLo0 out ∧ t.getReg .x15 = nodeLo1 out ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit out) ∧
      RegsPreserved tmInnerClob s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t)
    fun u2 ans ⟨hu2pc, hm0, hm1, hm2, hregs02, hmem02⟩ => by
      obtain ⟨u3, hstHA, hu3pc, hu3_10, hu3_11, hregs23, hmem23⟩ := hHA u2 hu2pc hregs02
      have hjal2 := md_jal_ra_at (lo := loHR) (w := wHR) (off := offHR) hle hwHR hdHR u3 hu3pc
      set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 offHR) with hu4
      have hu4pc : u4.pc = SG_PC_hout_red := by change u3.pc + signExtend21 offHR = _; rw [hu3pc, hpcHR]
      have hu4_reg : ∀ r, r ≠ .x1 → u4.getReg r = u3.getReg r := fun r hr => by
        rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hu4m0 : u4.getMem ADDR_HOUT = ans.extractLsb' 0 64 := by
        rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23, hm0]
      have hu4m1 : u4.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 := by
        rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23, hm1]
      have hu4m2 : u4.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := by
        rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23, hm2]
      have hu4_10 : u4.getReg .x10 = if isMerkle then 120#64 else 121#64 := by
        rw [hu4_reg .x10 (by decide), hu3_10]
      have hu4_11 : u4.getReg .x11 = 134#64 := by rw [hu4_reg .x11 (by decide), hu3_11]
      have hHR : ∃ u5 : MachineState, Steps signImage u4 15 18 u5 ∧
          u5.pc = u4.getReg .x1 &&& ~~~1#64 ∧
          u5.getReg .x14 = nodeLo0 (if isMerkle then merkleNodeOf ans else chainNodeOf ans) ∧
          u5.getReg .x15 = nodeLo1 (if isMerkle then merkleNodeOf ans else chainNodeOf ans) ∧
          u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (if isMerkle then merkleNodeOf ans else chainNodeOf ans)) ∧
          RegsPreserved houtRedClob u4 u5 ∧ ∀ a, u5.getMem a = u4.getMem a := by
        cases isMerkle with
        | false =>
          simpa using houtRed_chain_spec Base.codeAt_houtRed_sign u4 hu4pc ans hu4m0 hu4m1 hu4m2
            (by simpa using hu4_10) hu4_11
        | true =>
          simpa using houtRed_merkle_spec Base.codeAt_houtRed_sign u4 hu4pc ans hu4m0 hu4m1 hu4m2
            (by simpa using hu4_10) hu4_11
      obtain ⟨u5, hstHR, hu5pc, hu5_14, hu5_15, hu5_16, hregsHR, hmemHR⟩ := hHR
      have hu5pc' : u5.pc = BitVec.ofNat 64 (0x1f50 + 4 * (loHR + 1)) := by
        rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]
        have h4 : BitVec.ofNat 64 (0x1f50 + 4 * loHR) + 4#64 = BitVec.ofNat 64 (0x1f50 + 4 * (loHR + 1)) := by
          rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
        rw [h4]; exact bv_and_not1_even_m (by omega)
      have hu4p : RegsPreserved [.x1] u3 u4 := fun r hr => hu4_reg r (by intro h; subst h; simp at hr)
      have hhrSub : ∀ r, r ∈ houtRedClob → r ∈ tmInnerClob := by unfold houtRedClob tmInnerClob; decide
      have hregs25 : RegsPreserved tmInnerClob u2 u5 :=
        hregs23.trans (hu4p.trans hregsHR (by unfold tmInnerClob; decide) hhrSub) (fun _ h => h) (fun _ h => h)
      have hstAll : Steps signImage u2 (haSteps + 16) (haSteps + 19) u5 :=
        Steps.of_eq ((hstHA.trans hjal2).trans hstHR) (by omega) (by omega)
      exact simRun_of_steps_val_post ans hstAll
        ⟨hu5pc', hu5_14, hu5_15, hu5_16, hregs02.trans hregs25 (fun _ h => h) (fun _ h => h),
         fun a ha => by rw [hmemHR a, hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23 a, hmem02 a ha]⟩).conseq
    (by omega) fun t ans c ⟨hp, hst, hcyc, hblk, hcal⟩ _ =>
      ⟨hp, by omega, by omega, by omega, by omega⟩

/-! ============================================================================
    SECTION 3: Single-Pair Specs (`j = 2`, `j = 1`, `j = 0`)
    ============================================================================ -/

private theorem bv_two_pidx (pidx : Nat) (hp : pidx < 8) :
    (BitVec.ofNat 64 pidx <<< 1) = BitVec.ofNat 64 (2 * pidx) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv_two_pidx_add1 (pidx : Nat) (hp : pidx < 8) :
    (BitVec.ofNat 64 (2 * pidx) + 1#64) = BitVec.ofNat 64 (2 * pidx + 1) := by
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]

theorem bv_spM_off_valid (spM : Word) (off : Nat)
    (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (hoff : off ≤ 40) (hoal : off % 8 = 0) :
    accessValid (spM + BitVec.ofNat 64 off) 8 = true := by
  have ha : (spM + BitVec.ofNat 64 off).toNat = spM.toNat + off := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
  refine accessValid_of_nat _ 8 ?_ ?_
  · rw [ha]; unfold RODATA_LO MEMORY_BYTES at *; omega
  · rw [ha]; omega

private theorem bv_buf_off_valid (b : Bool) (idx off : Nat)
    (hidx : idx < 512) (hoff : off ≤ 16) (hoal : off % 8 = 0) :
    accessValid (bufAddr (rowBuf b) idx + BitVec.ofNat 64 off) 8 = true := by
  have ha := bufAddr_add_toNat b idx off hidx (by omega)
  have hb := rowBuf_toNat b
  refine accessValid_of_nat _ 8 ?_ ?_
  · rw [ha]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rw [hb] <;> unfold MEMORY_BYTES <;> omega
  · rw [ha]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rw [hb] <;> omega

private theorem bv_ebuf_off_valid (idx off : Nat)
    (hidx : idx < 16) (hoff : off ≤ 16) (hoal : off % 8 = 0) :
    accessValid (ebufAddr idx + BitVec.ofNat 64 off) 8 = true := by
  refine accessValid_of_nat _ 8 ?_ ?_
  · rw [ebufAddr_add_toNat idx off hidx (by omega)]; unfold MEMORY_BYTES; omega
  · rw [ebufAddr_add_toNat idx off hidx (by omega)]; omega

private theorem save_pair_cond_eq (who whoT sib d idx : Nat) :
    (match (if who = whoT then some (sib, d) else none) with
     | some (sib', d') => if idx = sib' then some d' else none
     | none => none) =
    (if who = whoT ∧ sib = idx then some d else none) := by
  by_cases h1 : who = whoT <;> by_cases h2 : sib = idx <;> simp [h1, h2, eq_comm]

private theorem ftsMergePairM_if_eq (pos s j who pidx cap : Nat) (isMerkle : Bool)
    (p : Prop) [Decidable p] (sib d : Nat) (lt rt : Node) :
    ftsMergePairM pos s j who pidx cap isMerkle (if p then some (sib, d) else none) lt rt =
    (do
      let gL ← ftsGuardWithSave pos s j who (2 * pidx) cap false (if p ∧ sib = 2 * pidx then some d else none) lt
      let gR ← ftsGuardWithSave pos s j who (2 * pidx + 1) cap false (if p ∧ sib = 2 * pidx + 1 then some d else none) rt
      let ans ← HashSpec.query (wireFtsNode pos s j who pidx gL.1 gR.1)
      pure (if isMerkle then merkleNodeOf ans else chainNodeOf ans, gL.2.or gR.2)) := by
  by_cases hp : p <;> simp [ftsMergePairM, hp, eq_comm]

private theorem xor1_zero_iff {n : Nat} (hn : n < 2) : (n ^^^ 1 = 0) ↔ n = 1 := by rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> decide
private theorem xor1_one_iff  {n : Nat} (hn : n < 2) : (n ^^^ 1 = 1) ↔ n = 0 := by rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> decide

/-- `j = 2` single merge pair (`0x1fcc#64` -> `0x1fcc#64` if `pidx + 1 < 4` else `0x213c#64`). -/
theorem mdJ2Pair_spec
    (pos rowS whoT leafT who pidx narrBase : Nat) (srcUseRcur : Bool)
    (cw : Cw3) (lt rt : Node)
    (hpos : pos < 2 ^ 37) (hrow : rowS < 16) (hwhoT : whoT < 512) (hleafT : leafT < 8)
    (hwho : who < 512) (hpidx : pidx < 4) (hnarr : narrBase + 3 ≤ 180)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 7)
    (hltCh : InChain lt) (hrtCh : InChain rt)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x1fcc#64) (hsp : s.getReg .x2 = spM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 leafT)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 whoT)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 pidx)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rowS)
    (hfr8 : s.getMem (spM + 8#64) = rowBuf srcUseRcur)
    (hfr32 : s.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase)
    (hlt : BufSlotAt s (rowBuf srcUseRcur) ((who * 8 + 2 * pidx) % W_FULL) lt)
    (hrt : BufSlotAt s (rowBuf srcUseRcur) ((who * 8 + (2 * pidx + 1)) % W_FULL) rt) :
    SimRun signImage s
      (ftsMergePairM pos rowS 2 who pidx PHYS_MID_2 false
        (if who = whoT then some (leafT ^^^ 1, cw 2) else none) lt rt) 639
      (fun t res c =>
        (t.pc = (if pidx + 1 < 4 then 0x1fcc#64 else 0x213c#64) ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
         t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
         t.getReg .x20 = BitVec.ofNat 64 (pidx + 1) ∧ t.getReg .x22 = BitVec.ofNat 64 rowS ∧
         RegsPreserved tmPairClob s t ∧
         InChain res.1 ∧ EbufSlotAt t pidx res.1 ∧
         (if who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) then
            ∃ n2, res.2 = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2
          else res.2 = none) ∧
         MemEqOutside
           (if who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32),
               (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32),
               (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220),
                  (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32)]) s t) ∧
        c.steps ≤ 639 ∧ c.cycles ≤ 669 + 15 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 15 ∧ c.calls = 15) := by
  have hpk := packCw3_zeroExtend cw (by omega) (by omega) (by omega)
  have hcw2ext := cw3_byte_extract cw (by omega) (by omega) (by omega) 2 (by decide)
  have hleafXor : leafT ^^^ 1 < 8 := Nat.xor_lt_two_pow hleafT (by decide : 1 < 2 ^ 3)
  have hidxL : (who * 8 + 2 * pidx) % W_FULL < 512 := Nat.mod_lt _ (by decide)
  have hidxR : (who * 8 + (2 * pidx + 1)) % W_FULL < 512 := Nat.mod_lt _ (by decide)
  have hbL : (BitVec.ofNat 64 leafT ^^^ 1#64) = BitVec.ofNat 64 (leafT ^^^ 1) := bv_xor_one_ofNat (by omega)
  -- Phase 1: Left guard (`mdSymJ2LPre` + `jal fts_guard_opt`)
  have hsubL : CodeAt signImage 0x1fcc#64 mdBlkJ2LPre := md_code_sub (lo := 31) (len := 29) (by decide)
  have hoblL : mdSymJ2LPre.res.obligs s := by
    have hv8  := bv_spM_off_valid spM 8 hspHi hspAl (by decide) (by decide)
    have hv32 := bv_spM_off_valid spM 32 hspHi hspAl (by decide) (by decide)
    have hvL0 := bv_buf_off_valid srcUseRcur ((who * 8 + 2 * pidx) % W_FULL) 0 hidxL (by decide) (by decide)
    have hvL8 := bv_buf_off_valid srcUseRcur ((who * 8 + 2 * pidx) % W_FULL) 8 hidxL (by decide) (by decide)
    have hvL16 := bv_buf_off_valid srcUseRcur ((who * 8 + 2 * pidx) % W_FULL) 16 hidxL (by decide) (by decide)
    simp only [Result.obligs, mdSymJ2LPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp, hx19, hx20, hfr8,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
      show (5#64 : Word).toNat % 64 = 5 from rfl,
      bv_two_pidx pidx (by omega),
      bv_mid_src_addr0 srcUseRcur who (2 * pidx) hwho (by omega),
      bv_mid_src_addr srcUseRcur who (2 * pidx) 8 hwho (by omega) (by decide),
      bv_mid_src_addr srcUseRcur who (2 * pidx) 16 hwho (by omega) (by decide)]
    simp only [hv8, hv32, hvL0, hvL8, hvL16, true_and, and_true]
  have hstL0 : Steps signImage s 29 29 (mdSymJ2LPre.res.st.toState s (mdSymJ2LPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound mdSymJ2LPre hsubL s hpc hoblL) rfl rfl
  set u1 := mdSymJ2LPre.res.st.toState s (mdSymJ2LPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x2040#64 := by simp only [hu1, SymState.toState_pc, mdSymJ2LPre.res, E.eval]
  have hregs01 : RegsPreserved tmJ1InnerClob s u1 := SymState.regsPreserved mdPresJ2LPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil mdNilJ2LPre s _
  have hjalL := md_jal_ra_at (lo := 60) (w := 0xa59ff0ef#32) (off := 0x1ffa58#21) (by decide) rfl rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ffa58#21) with hu2
  have hu2pc : u2.pc = SG_PC_fts_guard_opt := by
    change u1.pc + signExtend21 0x1ffa58#21 = SG_PC_fts_guard_opt; rw [hu1pc, SG_PC_fts_guard_opt]; decide
  have hu2reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (if decide (who = whoT ∧ leafT ^^^ 1 = 2 * pidx) then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx9, hx19, hx20, show (1#64 : Word).toNat % 64 = 1 from rfl,
      bv_two_pidx pidx (by omega)]
    rw [hbL]
    change (if BitVec.ult ((BitVec.ofNat 64 (leafT ^^^ 1) ^^^ BitVec.ofNat 64 (2 * pidx)) |||
        (BitVec.ofNat 64 who ^^^ BitVec.ofNat 64 whoT)) 1#64 then 1#64 else 0#64) = _
    rw [bv_ult_or_one_eq (by omega) (by omega) (by omega) (by omega)]
    by_cases h1 : who = whoT <;> by_cases h2 : leafT ^^^ 1 = 2 * pidx <;> simp [h1, h2]
  have hfgL := ftsGuardOpt_wire_spec rowS 2 who (2 * pidx) pos PHYS_MID_2 (cw 2) narrBase
    false (decide (who = whoT ∧ leafT ^^^ 1 = 2 * pidx)) lt
    (by omega) (by decide) hwho (by omega) (by decide) (by unfold PHYS_MID_2; omega) (by omega)
    spM (by omega) (by omega) hspAl u2 hu2pc
    (by rw [hu2reg .x2 (by decide), hregs01 .x2 (by decide), hsp])
    (by rw [hu2reg .x10 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get,
          E.eval, BinOp.eval, hx19, hx20, hx22,
          show (1#64 : Word).toNat % 64 = 1 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl,
          show (16#64 : Word).toNat % 64 = 16 from rfl, show (26#64 : Word).toNat % 64 = 26 from rfl,
          bv_two_pidx pidx (by omega)]
        exact w0MidGuard_j2_bv rowS who (2 * pidx) (by omega) hwho (by omega))
    (by rw [hu2reg .x11 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval, hx4])
    (by rw [hu2reg .x12 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
    (by rw [hu2reg .x13 (by decide), hu1_13])
    (by rw [hu2reg .x14 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval,
          hsp, hx19, hx20, hfr8, show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
          show (5#64 : Word).toNat % 64 = 5 from rfl, bv_two_pidx pidx (by omega),
          bv_mid_src_addr0 srcUseRcur who (2 * pidx) hwho (by omega)]; exact hlt.1)
    (by rw [hu2reg .x15 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval,
          hsp, hx19, hx20, hfr8, show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
          show (5#64 : Word).toNat % 64 = 5 from rfl, bv_two_pidx pidx (by omega),
          bv_mid_src_addr srcUseRcur who (2 * pidx) 8 hwho (by omega) (by decide)]; exact hlt.2.1)
    (by rw [hu2reg .x16 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval,
          hsp, hx19, hx20, hfr8, show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
          show (5#64 : Word).toNat % 64 = 5 from rfl, bv_two_pidx pidx (by omega),
          bv_mid_src_addr srcUseRcur who (2 * pidx) 16 hwho (by omega) (by decide)]; exact hlt.2.2)
    (by rw [hu2reg .x17 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
    (by rw [hu2reg .x5 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval,
          hx18, hpk, show (16#64 : Word).toNat % 64 = 16 from rfl]; simpa using hcw2ext)
    (by rw [hu2reg .x6 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval, hsp, hfr32])
  have hRunL : SimRun signImage s
      (ftsGuardWithSave pos rowS 2 who (2 * pidx) PHYS_MID_2 false
        (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx then some (cw 2) else none) lt) 286
      (fun u3 gL c =>
        (u3.pc = 0x2044#64 ∧
         u3.getReg .x2 = spM ∧ u3.getReg .x4 = BitVec.ofNat 64 pos ∧
         u3.getReg .x8 = BitVec.ofNat 64 leafT ∧ u3.getReg .x9 = BitVec.ofNat 64 whoT ∧
         u3.getReg .x18 = s.getReg .x18 ∧ u3.getReg .x19 = BitVec.ofNat 64 who ∧
         u3.getReg .x20 = BitVec.ofNat 64 pidx ∧ u3.getReg .x21 = BitVec.ofNat 64 (2 * pidx) ∧
         u3.getReg .x22 = BitVec.ofNat 64 rowS ∧
         u3.getReg .x14 = nodeLo0 gL.1 ∧ u3.getReg .x15 = nodeLo1 gL.1 ∧
         u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gL.1) ∧
         InChain gL.1 ∧ (∀ m, gL.2 = some m → InChain m) ∧
         RegsPreserved tmJ1InnerClob s u3 ∧
         (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx then ∃ mid, gL.2 = some mid ∧ NarrSlotAt u3 narrBase mid else gL.2 = none) ∧
         MemEqOutside
           (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u3) ∧
        c.steps ≤ 286 ∧ c.cycles ≤ 300 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7) := by
    have hst02 : Steps signImage s 30 30 u2 := Steps.of_eq (hstL0.trans hjalL) rfl rfl
    have hfgL' := SimRun.steps_then hst02 hfgL
    simp only [decide_eq_true_eq] at hfgL'
    refine hfgL'.conseq (by decide) ?_
    rintro u3 gL c ⟨c', ⟨hu3pc, hu3_14, hu3_15, hu3_16, _, hchL, hregsFG, hmemFG, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
    have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 (2 * pidx) := by
      simp only [hu1, SymState.toState_getReg, mdSymJ2LPre.res, RegFile.get, E.eval, BinOp.eval,
        hx20, show (1#64 : Word).toNat % 64 = 1 from rfl, bv_two_pidx pidx (by omega)]
    have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2reg r (by intro h; subst h; simp at hr)
    have hfgSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
    have hregs03 : RegsPreserved tmJ1InnerClob s u3 :=
      hregs01.trans (hu2p.trans hregsFG (by unfold tmJ1InnerClob tmInnerClob; decide) hfgSub) (fun _ h => h) (fun _ h => h)
    have hu3pc' : u3.pc = 0x2044#64 := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
    have hchL' := hchL trivial hltCh
    have hmem23 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01 a]
    refine ⟨⟨hu3pc',
      (hregs03 .x2 (by decide)).trans hsp, (hregs03 .x4 (by decide)).trans hx4,
      (hregs03 .x8 (by decide)).trans hx8, (hregs03 .x9 (by decide)).trans hx9,
      hregs03 .x18 (by decide), (hregs03 .x19 (by decide)).trans hx19,
      (hregs03 .x20 (by decide)).trans hx20,
      (hregsFG .x21 (by decide)).trans ((hu2reg .x21 (by decide)).trans hu1_21),
      (hregs03 .x22 (by decide)).trans hx22,
      hu3_14, hu3_15, hu3_16, hchL'.1, hchL'.2, hregs03, ?_, ?_⟩,
      by simp [ExecCost.add]; unfold PHYS_MID_2 at hst; omega,
      by simp [ExecCost.add]; unfold PHYS_MID_2 at hcyc; omega,
      by simp [ExecCost.add, hblk, PHYS_MID_2], by simp [ExecCost.add, hcal, PHYS_MID_2]⟩
    · split_ifs at hmemFG ⊢; exact hmemFG.1; exact hmemFG.1
    · split_ifs at hmemFG ⊢ <;> (intro a ha; rw [hmemFG.2 a ha, hmem23 a])
  -- Phase 2: Right guard + Merge + Store
  rw [ftsMergePairM_if_eq]
  refine (simRun_bind_cost hRunL (m₂ := 353) (y₂ := 369 + 8 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 8) (k₂ := 8)
    (Q := fun t (res : Node × Option Node) =>
      t.pc = (if pidx + 1 < 4 then 0x1fcc#64 else 0x213c#64) ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x20 = BitVec.ofNat 64 (pidx + 1) ∧ t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmPairClob s t ∧ InChain res.1 ∧ EbufSlotAt t pidx res.1 ∧
      (if who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) then
         ∃ n2, res.2 = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2
       else res.2 = none) ∧
      MemEqOutside
        (if who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) then
           [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32),
            (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32),
            (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32)]) s t)
    fun u3 gL ⟨hu3pc, hu3_2, hu3_4, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_21, hu3_22,
        hu3_14, hu3_15, hu3_16, hchL1, hchL2, hregs03, hsaveL, hmem03⟩ => by
      have hu3_fr8 : u3.getMem (spM + 8#64) = rowBuf srcUseRcur := by
        have ha : (spM + 8#64).toNat = spM.toNat + 8 := by
          rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
        rw [hmem03 _ (by intro rng hr; split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)), hfr8]
      have hu3_fr32 : u3.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase := by
        have ha : (spM + 32#64).toNat = spM.toNat + 32 := by
          rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
        rw [hmem03 _ (by intro rng hr; split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)), hfr32]
      have hu3_rt : BufSlotAt u3 (rowBuf srcUseRcur) ((who * 8 + (2 * pidx + 1)) % W_FULL) rt := by
        have hb := rowBuf_toNat srcUseRcur
        refine bufSlotAt_of_frame hrt hmem03 (fun rng hr => ?_) hidxR
        split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (cases srcUseRcur <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rw [hb] <;> omega))
      -- Right guard (`mdSymJ2RPre` + `jal fts_guard_opt`)
      have hsubR : CodeAt signImage 0x2044#64 mdBlkJ2RPre := md_code_sub (lo := 61) (len := 32) (by decide)
      have hoblR : mdSymJ2RPre.res.obligs u3 := by
        have hv8  := bv_spM_off_valid spM 8 hspHi hspAl (by decide) (by decide)
        have hv32 := bv_spM_off_valid spM 32 hspHi hspAl (by decide) (by decide)
        have hvR0 := bv_buf_off_valid srcUseRcur ((who * 8 + (2 * pidx + 1)) % W_FULL) 0 hidxR (by decide) (by decide)
        have hvR8 := bv_buf_off_valid srcUseRcur ((who * 8 + (2 * pidx + 1)) % W_FULL) 8 hidxR (by decide) (by decide)
        have hvR16 := bv_buf_off_valid srcUseRcur ((who * 8 + (2 * pidx + 1)) % W_FULL) 16 hidxR (by decide) (by decide)
        simp only [Result.obligs, mdSymJ2RPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu3_2, hu3_19, hu3_21, hu3_fr8,
          show (3#64 : Word).toNat % 64 = 3 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_two_pidx_add1 pidx (by omega),
          bv_mid_src_addr0 srcUseRcur who (2 * pidx + 1) hwho (by omega),
          bv_mid_src_addr srcUseRcur who (2 * pidx + 1) 8 hwho (by omega) (by decide),
          bv_mid_src_addr srcUseRcur who (2 * pidx + 1) 16 hwho (by omega) (by decide)]
        simp only [hv8, hv32, hvR0, hvR8, hvR16, true_and, and_true]
      have hstR0 : Steps signImage u3 32 32 (mdSymJ2RPre.res.st.toState u3 (mdSymJ2RPre.res.pc.eval u3)) :=
        Steps.of_eq (symRun_sound mdSymJ2RPre hsubR u3 hu3pc hoblR) rfl rfl
      set u4 := mdSymJ2RPre.res.st.toState u3 (mdSymJ2RPre.res.pc.eval u3) with hu4
      have hu4pc : u4.pc = 0x20c4#64 := by simp only [hu4, SymState.toState_pc, mdSymJ2RPre.res, E.eval]
      have hregs34 : RegsPreserved tmJ1InnerClob u3 u4 := SymState.regsPreserved mdPresJ2RPre u3 _
      have hmem34 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil mdNilJ2RPre u3 _
      have hjalR := md_jal_ra_at (lo := 93) (w := 0x9d5ff0ef#32) (off := 0x1ff9d4#21) (by decide) rfl rfl u4 hu4pc
      set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ff9d4#21) with hu5
      have hu5pc : u5.pc = SG_PC_fts_guard_opt := by
        change u4.pc + signExtend21 0x1ff9d4#21 = SG_PC_fts_guard_opt; rw [hu4pc, SG_PC_fts_guard_opt]; decide
      have hu5reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
        rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 (if decide (who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1) then 1 else 0) := by
        simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval,
          hu3_8, hu3_9, hu3_19, hu3_21, bv_two_pidx_add1 pidx (by omega)]
        rw [hbL]
        change (if BitVec.ult ((BitVec.ofNat 64 (leafT ^^^ 1) ^^^ BitVec.ofNat 64 (2 * pidx + 1)) |||
            (BitVec.ofNat 64 who ^^^ BitVec.ofNat 64 whoT)) 1#64 then 1#64 else 0#64) = _
        rw [bv_ult_or_one_eq (by omega) (by omega) (by omega) (by omega)]
        by_cases h1 : who = whoT <;> by_cases h2 : leafT ^^^ 1 = 2 * pidx + 1 <;> simp [h1, h2]
      have hfgR := ftsGuardOpt_wire_spec rowS 2 who (2 * pidx + 1) pos PHYS_MID_2 (cw 2) narrBase
        false (decide (who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1)) rt
        (by omega) (by decide) hwho (by omega) (by decide) (by unfold PHYS_MID_2; omega) (by omega)
        spM (by omega) (by omega) hspAl u5 hu5pc
        (by rw [hu5reg .x2 (by decide), hregs34 .x2 (by decide), hu3_2])
        (by rw [hu5reg .x10 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get,
              E.eval, BinOp.eval, hu3_19, hu3_21, hu3_22,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
              show (26#64 : Word).toNat % 64 = 26 from rfl, bv_two_pidx_add1 pidx (by omega)]
            exact w0MidGuard_j2_bv rowS who (2 * pidx + 1) (by omega) hwho (by omega))
        (by rw [hu5reg .x11 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_4])
        (by rw [hu5reg .x12 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu5reg .x13 (by decide), hu4_13])
        (by rw [hu5reg .x14 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_2, hu3_19, hu3_21, hu3_fr8, show (3#64 : Word).toNat % 64 = 3 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
              bv_two_pidx_add1 pidx (by omega),
              bv_mid_src_addr0 srcUseRcur who (2 * pidx + 1) hwho (by omega)]; exact hu3_rt.1)
        (by rw [hu5reg .x15 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_2, hu3_19, hu3_21, hu3_fr8, show (3#64 : Word).toNat % 64 = 3 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
              bv_two_pidx_add1 pidx (by omega),
              bv_mid_src_addr srcUseRcur who (2 * pidx + 1) 8 hwho (by omega) (by decide)]; exact hu3_rt.2.1)
        (by rw [hu5reg .x16 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_2, hu3_19, hu3_21, hu3_fr8, show (3#64 : Word).toNat % 64 = 3 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
              bv_two_pidx_add1 pidx (by omega),
              bv_mid_src_addr srcUseRcur who (2 * pidx + 1) 16 hwho (by omega) (by decide)]; exact hu3_rt.2.2)
        (by rw [hu5reg .x17 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu5reg .x5 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_18, hx18, hpk, show (16#64 : Word).toNat % 64 = 16 from rfl]; simpa using hcw2ext)
        (by rw [hu5reg .x6 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_2, hu3_fr32])
      have hRunR : SimRun signImage u3
          (ftsGuardWithSave pos rowS 2 who (2 * pidx + 1) PHYS_MID_2 false
            (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1 then some (cw 2) else none) rt) 289
          (fun u6 gR c =>
            (u6.pc = 0x20c8#64 ∧
             u6.getReg .x24 = nodeLo0 gL.1 ∧ u6.getReg .x25 = nodeLo1 gL.1 ∧
             u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL.1) ∧
             u6.getReg .x14 = nodeLo0 gR.1 ∧ u6.getReg .x15 = nodeLo1 gR.1 ∧
             u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR.1) ∧
             InChain gR.1 ∧ (∀ m, gR.2 = some m → InChain m) ∧
             RegsPreserved tmJ1InnerClob u3 u6 ∧
             (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1 then ∃ mid, gR.2 = some mid ∧ NarrSlotAt u6 narrBase mid else gR.2 = none) ∧
             MemEqOutside
               (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1 then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]) u3 u6) ∧
            c.steps ≤ 289 ∧ c.cycles ≤ 303 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7) := by
        have hst35 : Steps signImage u3 33 33 u5 := Steps.of_eq (hstR0.trans hjalR) rfl rfl
        have hfgR' := SimRun.steps_then hst35 hfgR
        simp only [decide_eq_true_eq] at hfgR'
        refine hfgR'.conseq (by decide) ?_
        rintro u6 gR c ⟨c', ⟨hu6pc, hu6_14, hu6_15, hu6_16, _, hchR, hregsFG, hmemFG, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
        have hu4_24 : u4.getReg .x24 = nodeLo0 gL.1 := by
          simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_14]
        have hu4_25 : u4.getReg .x25 = nodeLo1 gL.1 := by
          simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_15]
        have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL.1) := by
          simp only [hu4, SymState.toState_getReg, mdSymJ2RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_16]
        have hu5p : RegsPreserved [.x1] u4 u5 := fun r hr => hu5reg r (by intro h; subst h; simp at hr)
        have hfgSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
        have hregs36 : RegsPreserved tmJ1InnerClob u3 u6 :=
          hregs34.trans (hu5p.trans hregsFG (by unfold tmJ1InnerClob tmInnerClob; decide) hfgSub) (fun _ h => h) (fun _ h => h)
        have hu6pc' : u6.pc = 0x20c8#64 := by
          rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
        have hchR' := hchR trivial hrtCh
        have hmem35 : ∀ a, u5.getMem a = u3.getMem a := fun a => by
          rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34 a]
        refine ⟨⟨hu6pc',
          (hregsFG .x24 (by decide)).trans ((hu5reg .x24 (by decide)).trans hu4_24),
          (hregsFG .x25 (by decide)).trans ((hu5reg .x25 (by decide)).trans hu4_25),
          (hregsFG .x26 (by decide)).trans ((hu5reg .x26 (by decide)).trans hu4_26),
          hu6_14, hu6_15, hu6_16, hchR'.1, hchR'.2, hregs36, ?_, ?_⟩,
          by simp [ExecCost.add]; unfold PHYS_MID_2 at hst; omega,
          by simp [ExecCost.add]; unfold PHYS_MID_2 at hcyc; omega,
          by simp [ExecCost.add, hblk, PHYS_MID_2], by simp [ExecCost.add, hcal, PHYS_MID_2]⟩
        · split_ifs at hmemFG ⊢; exact hmemFG.1; exact hmemFG.1
        · split_ifs at hmemFG ⊢ <;> (intro a ha; rw [hmemFG.2 a ha, hmem35 a])
      -- Bind Right guard -> Pair merge + StoreLoop
      refine simRun_bind_cost hRunR (m₂ := 64) (y₂ := 66 + ORACLE_QUERY_RISCV_CYCLES) (b₂ := 1) (k₂ := 1)
        fun u6 gR ⟨hu6pc, hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, _, hchR2, hregs36, hsaveR, hmem36⟩ => by
        have hsubP : CodeAt signImage 0x20c8#64 mdBlkJ2PairPre := md_code_sub (lo := 94) (len := 15) (by decide)
        have hstP : Steps signImage u6 15 15 (mdSymJ2PairPre.res.st.toState u6 (mdSymJ2PairPre.res.pc.eval u6)) :=
          Steps.of_eq (symRun_sound mdSymJ2PairPre hsubP u6 hu6pc trivial) rfl rfl
        set u7 := mdSymJ2PairPre.res.st.toState u6 (mdSymJ2PairPre.res.pc.eval u6) with hu7
        have hu7pc : u7.pc = 0x2104#64 := by simp only [hu7, SymState.toState_pc, mdSymJ2PairPre.res, E.eval]
        have hregs67 : RegsPreserved tmInnerClob u6 u7 := SymState.regsPreserved mdPresJ2PairPre u6 _
        have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil mdNilJ2PairPre u6 _
        have hu6_4 : u6.getReg .x4 = BitVec.ofNat 64 pos := (hregs36 .x4 (by decide)).trans hu3_4
        have hu6_19 : u6.getReg .x19 = BitVec.ofNat 64 who := (hregs36 .x19 (by decide)).trans hu3_19
        have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 pidx := (hregs36 .x20 (by decide)).trans hu3_20
        have hu6_22 : u6.getReg .x22 = BitVec.ofNat 64 rowS := (hregs36 .x22 (by decide)).trans hu3_22
        have hmt := mdMergeTail_spec 109 112 (by decide) (by decide)
          0xb74ff0ef#32 0x1ff374#21 rfl rfl (by decide)
          0xa70ff0ef#32 0x1ff270#21 rfl rfl (by decide)
          false 2
          (w0FtsNode rowS 2 who pidx) pos (by unfold w0FtsNode TAG_FTS_NODE; omega) gL.1 gR.1 u7 hu7pc
          (fun ua hua _ => by
            have hsubHA : CodeAt signImage 0x2108#64 mdBlkJ2HoutArgs := md_code_sub (lo := 110) (len := 2) (by decide)
            exact ⟨mdSymJ2HoutArgs.res.st.toState ua (mdSymJ2HoutArgs.res.pc.eval ua),
              Steps.of_eq (symRun_sound mdSymJ2HoutArgs hsubHA ua hua trivial) rfl rfl,
              by simp only [SymState.toState_pc, mdSymJ2HoutArgs.res, E.eval],
              by simp only [SymState.toState_getReg, mdSymJ2HoutArgs.res, RegFile.get, E.eval, BinOp.eval]; rfl,
              by simp only [SymState.toState_getReg, mdSymJ2HoutArgs.res, RegFile.get, E.eval, BinOp.eval],
              SymState.regsPreserved mdPresJ2HoutArgs ua _,
              SymState.memEq_of_nil mdNilJ2HoutArgs ua _⟩)
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval,
                hu6_22, hu6_19, hu6_20, show (8#64 : Word).toNat % 64 = 8 from rfl,
                show (24#64 : Word).toNat % 64 = 24 from rfl, show (36#64 : Word).toNat % 64 = 36 from rfl]
              exact w0MidNode_j2_bv rowS who pidx (by omega) hwho hpidx)
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_4])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_24])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_25])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_26])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_14])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_15])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ2PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_16])
        rw [pairQuery_eq_wireFtsNode] at hmt
        have hRunM := simRun_steps_then_cost hstP hmt
        refine simRun_bind_cost hRunM (m₂ := 10) (y₂ := 10) (b₂ := 0) (k₂ := 0)
          fun u8 ans ⟨hu8pc, hu8_14, hu8_15, hu8_16, hregs78, hmem78⟩ => by
          have hregs68 : RegsPreserved tmInnerClob u6 u8 := hregs67.trans hregs78 (fun _ h => h) (fun _ h => h)
          have hu8_20 : u8.getReg .x20 = BitVec.ofNat 64 pidx := (hregs68 .x20 (by decide)).trans hu6_20
          have hsubS : CodeAt signImage 0x2114#64 mdBlkJ2StoreLoop := md_code_sub (lo := 113) (len := 10) (by decide)
          have hoblS : mdSymJ2StoreLoop.res.obligs u8 := by
            have hv0 := bv_ebuf_off_valid pidx 0 (by omega) (by decide) (by decide)
            have hv8 := bv_ebuf_off_valid pidx 8 (by omega) (by decide) (by decide)
            have hv16 := bv_ebuf_off_valid pidx 16 (by omega) (by decide) (by decide)
            simp only [Result.obligs, mdSymJ2StoreLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
              bv_ebuf_idx_off pidx 0 (by omega) (by decide),
              bv_ebuf_idx_off pidx 8 (by omega) (by decide),
              bv_ebuf_idx_off pidx 16 (by omega) (by decide)]
            simp only [hv0, hv8, hv16, true_and, and_true]
          have hstS : Steps signImage u8 10 10 (mdSymJ2StoreLoop.res.st.toState u8 (mdSymJ2StoreLoop.res.pc.eval u8)) :=
            Steps.of_eq (symRun_sound mdSymJ2StoreLoop hsubS u8 hu8pc hoblS) rfl rfl
          set t := mdSymJ2StoreLoop.res.st.toState u8 (mdSymJ2StoreLoop.res.pc.eval u8) with ht
          have hregs8t : RegsPreserved tmPairClob u8 t := SymState.regsPreserved mdPresJ2StoreLoop u8 _
          have hregs0t : RegsPreserved tmPairClob s t := by
            have h1 : RegsPreserved tmPairClob s u6 :=
              hregs03.trans hregs36 (by unfold tmPairClob; decide) (by unfold tmPairClob; decide)
            have h2 : RegsPreserved tmPairClob u6 u8 :=
              hregs68.mono (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide)
            exact (h1.trans h2 (fun _ h => h) (fun _ h => h)).trans hregs8t (fun _ h => h) (fun _ h => h)
          have hmem8t : MemEqOutside [(0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32)] u8 t :=
            SymState.memEqOutside _ _ (by
              intro kv hkv addr had
              have hdisj := had (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32) List.mem_cons_self
              simp only [mdSymJ2StoreLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl | rfl <;>
                (simp only [Addr.eval, E.eval, BinOp.eval, hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
                   bv_ebuf_idx_off pidx 0 (by omega) (by decide),
                   bv_ebuf_idx_off pidx 8 (by omega) (by decide),
                   bv_ebuf_idx_off pidx 16 (by omega) (by decide)]
                 intro heq; have h := congrArg BitVec.toNat heq
                 rw [ebufAddr_add_toNat pidx _ (by omega) (by decide)] at h; omega))
          have hmem0t : MemEqOutside
              (if who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) then
                 [(0x1000, 0x1040), (0x1200, 0x1220),
                  (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32),
                  (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32),
                  (spM.toNat - 48, spM.toNat)]
               else [(0x1000, 0x1040), (0x1200, 0x1220),
                     (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32)]) s t := by
            intro a ha
            have ha8t : a.toNat < 0x1400 + 32 * pidx ∨ 0x1400 + 32 * pidx + 32 ≤ a.toNat := by
              split_ifs at ha <;> exact ha (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32) (by simp)
            have ha78 : ∀ r ∈ [(0x1000, 0x1040), (0x1200, 0x1220)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr; split_ifs at ha <;> exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
            rw [hmem8t a (by intro r hr; simp at hr; subst hr; exact ha8t), hmem78 a ha78, hmem67 a]
            have ha36 : ∀ r ∈ (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1 then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              by_cases hR : who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1
              · simp only [eq_true hR, ↓reduceIte] at hr
                have hOR : who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) := ⟨hR.1, Or.inr hR.2⟩
                simp only [eq_true hOR, ↓reduceIte] at ha
                exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
              · simp only [hR, ↓reduceIte] at hr; exact ha78 r hr
            have ha03 : ∀ r ∈ (if who = whoT ∧ leafT ^^^ 1 = 2 * pidx then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * narrBase, 0x2000 + 32 * narrBase + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              by_cases hL : who = whoT ∧ leafT ^^^ 1 = 2 * pidx
              · simp only [eq_true hL, ↓reduceIte] at hr
                have hOR : who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) := ⟨hL.1, Or.inl hL.2⟩
                simp only [eq_true hOR, ↓reduceIte] at ha
                exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
              · simp only [hL, ↓reduceIte] at hr; exact ha78 r hr
            rw [hmem36 a ha36, hmem03 a ha03]
          have hadd1 : BitVec.ofNat 64 pidx + 1#64 = BitVec.ofNat 64 (pidx + 1) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          have htpc : t.pc = if pidx + 1 < 4 then 0x1fcc#64 else 0x213c#64 := by
            simp only [ht, SymState.toState_pc, mdSymJ2StoreLoop.res, E.eval, CmpOp.eval, BinOp.eval, hu8_20, hadd1,
              show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ult_nat_iff (a := pidx + 1) (b := 4) (by omega) (by decide)]
            by_cases hlt4 : pidx + 1 < 4 <;> simp [hlt4]
          have ht20 : t.getReg .x20 = BitVec.ofNat 64 (pidx + 1) := by
            simp only [ht, SymState.toState_getReg, mdSymJ2StoreLoop.res, RegFile.get, E.eval, BinOp.eval, hu8_20, hadd1]
          have hne08 : ebufAddr pidx ≠ ebufAddr pidx + 8#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [ebufAddr_add_toNat pidx 8 (by omega) (by decide), show (ebufAddr pidx).toNat = 0x1400 + 32 * pidx from by simpa [BitVec.add_zero] using ebufAddr_add_toNat pidx 0 (by omega) (by decide)] at this; omega
          have hne016 : ebufAddr pidx ≠ ebufAddr pidx + 16#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [ebufAddr_add_toNat pidx 16 (by omega) (by decide), show (ebufAddr pidx).toNat = 0x1400 + 32 * pidx from by simpa [BitVec.add_zero] using ebufAddr_add_toNat pidx 0 (by omega) (by decide)] at this; omega
          have hne816 : ebufAddr pidx + 8#64 ≠ ebufAddr pidx + 16#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [ebufAddr_add_toNat pidx 8 (by omega) (by decide), ebufAddr_add_toNat pidx 16 (by omega) (by decide)] at this; omega
          have htebuf : EbufSlotAt t pidx (chainNodeOf ans) := by
            refine ⟨?_, ?_, ?_⟩
            · simp only [ht, SymState.toState_getMem, mdSymJ2StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_ebuf_idx_off pidx 0 (by omega) (by decide),
                bv_ebuf_idx_off pidx 8 (by omega) (by decide),
                bv_ebuf_idx_off pidx 16 (by omega) (by decide), BitVec.add_zero,
                hne08, hne016, ite_false, ite_true]; exact hu8_14
            · simp only [ht, SymState.toState_getMem, mdSymJ2StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_ebuf_idx_off pidx 0 (by omega) (by decide),
                bv_ebuf_idx_off pidx 8 (by omega) (by decide),
                bv_ebuf_idx_off pidx 16 (by omega) (by decide), BitVec.add_zero,
                hne816, ite_false, ite_true]; exact hu8_15
            · simp only [ht, SymState.toState_getMem, mdSymJ2StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_20, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_ebuf_idx_off pidx 0 (by omega) (by decide),
                bv_ebuf_idx_off pidx 8 (by omega) (by decide),
                bv_ebuf_idx_off pidx 16 (by omega) (by decide), BitVec.add_zero, ite_true]; exact hu8_16
          have hmem6t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * pidx, 0x1400 + 32 * pidx + 32)] u6 t :=
            fun a ha => by
              rw [hmem8t a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
                  hmem78 a (fun r hr => ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)),
                  hmem67 a]
          have hsaveOR : if who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) then
              ∃ n2, gL.2.or gR.2 = some n2 ∧ InChain n2 ∧ NarrSlotAt t narrBase n2
            else gL.2.or gR.2 = none := by
            by_cases hL : who = whoT ∧ leafT ^^^ 1 = 2 * pidx
            · have hR : ¬(who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1) := by omega
              have hOR : who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) := ⟨hL.1, Or.inl hL.2⟩
              simp only [eq_true hL, eq_false hR, eq_true hOR, ↓reduceIte] at hsaveL hsaveR hmem36 ⊢
              obtain ⟨mid, hmid, hns3⟩ := hsaveL
              have hns6 : NarrSlotAt u6 narrBase mid := narrSlotAt_of_frame hns3 hmem36
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega) (by omega)
              have hnst : NarrSlotAt t narrBase mid := narrSlotAt_of_frame hns6 hmem6t
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega) (by omega)
              exact ⟨mid, by simp [hmid, Option.or], hchL2 mid hmid, hnst⟩
            · by_cases hR : who = whoT ∧ leafT ^^^ 1 = 2 * pidx + 1
              · have hOR : who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1) := ⟨hR.1, Or.inr hR.2⟩
                simp only [eq_false hL, eq_true hR, eq_true hOR, ↓reduceIte] at hsaveL hsaveR ⊢
                obtain ⟨mid, hmid, hns6⟩ := hsaveR
                have hnst : NarrSlotAt t narrBase mid := narrSlotAt_of_frame hns6 hmem6t
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega) (by omega)
                exact ⟨mid, by simp [hsaveL, hmid, Option.or], hchR2 mid hmid, hnst⟩
              · have hOR : ¬(who = whoT ∧ (leafT ^^^ 1 = 2 * pidx ∨ leafT ^^^ 1 = 2 * pidx + 1)) := by
                  rintro ⟨hw, h1 | h2⟩; exact hL ⟨hw, h1⟩; exact hR ⟨hw, h2⟩
                simp only [eq_false hL, eq_false hR, eq_false hOR, ↓reduceIte] at hsaveL hsaveR ⊢
                simp [hsaveL, hsaveR, Option.or]
          exact simRun_of_steps_val_post (chainNodeOf ans, gL.2.or gR.2) hstS
            ⟨htpc, (hregs0t .x2 (by decide)).trans hsp, (hregs0t .x4 (by decide)).trans hx4,
             (hregs0t .x8 (by decide)).trans hx8, (hregs0t .x9 (by decide)).trans hx9,
             hregs0t .x18 (by decide), (hregs0t .x19 (by decide)).trans hx19, ht20,
             (hregs0t .x22 (by decide)).trans hx22, hregs0t,
             inChain_chainNodeOf ans, htebuf, hsaveOR, hmem0t⟩)

/-- `j = 1` single merge pair (`0x2140#64` -> `0x2140#64` if `pidx + 1 < 2` else `0x22b4#64`). -/
theorem mdJ1Pair_spec
    (pos rowS whoT leafT who pidx narrBase : Nat)
    (cw : Cw3) (lt rt : Node)
    (hpos : pos < 2 ^ 37) (hrow : rowS < 16) (hwhoT : whoT < 512) (hleafT : leafT < 8)
    (hwho : who < 512) (hpidx : pidx < 2) (hnarr : narrBase + 3 ≤ 180)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 7)
    (hltCh : InChain lt) (hrtCh : InChain rt)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x2140#64) (hsp : s.getReg .x2 = spM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 leafT)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 whoT)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 pidx)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rowS)
    (hfr32 : s.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase)
    (hlt : EbufSlotAt s (2 * pidx) lt)
    (hrt : EbufSlotAt s (2 * pidx + 1) rt) :
    SimRun signImage s
      (ftsMergePairM pos rowS 1 who pidx PHYS_MID_1 false
        (if who = whoT then some ((leafT / 2) ^^^ 1, cw 1) else none) lt rt) 640
      (fun t res c =>
        (t.pc = (if pidx + 1 < 2 then 0x2140#64 else 0x22b4#64) ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
         t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
         t.getReg .x20 = BitVec.ofNat 64 (pidx + 1) ∧ t.getReg .x22 = BitVec.ofNat 64 rowS ∧
         RegsPreserved tmPairClob s t ∧
         InChain res.1 ∧ EbufSlotAt t (4 + pidx) res.1 ∧
         (if who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) then
            ∃ n1, res.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt t (narrBase + 1) n1
          else res.2 = none) ∧
         MemEqOutside
           (if who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32),
               (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32),
               (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220),
                  (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32)]) s t) ∧
        c.steps ≤ 640 ∧ c.cycles ≤ 670 + 15 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 15 ∧ c.calls = 15) := by
  have hpk := packCw3_zeroExtend cw (by omega) (by omega) (by omega)
  have hcw1ext := cw3_byte_extract cw (by omega) (by omega) (by omega) 1 (by decide)
  have hldiv : leafT / 2 < 4 := by omega
  have hleafXor : (leafT / 2) ^^^ 1 < 4 := Nat.xor_lt_two_pow hldiv (by decide : 1 < 2 ^ 2)
  have hbL : (BitVec.ofNat 64 leafT >>> 1) ^^^ 1#64 = BitVec.ofNat 64 ((leafT / 2) ^^^ 1) := by
    rw [bv_shr_ofNat (by omega), show (2 : Nat) ^ 1 = 2 from rfl, bv_xor_one_ofNat (by omega)]
  have hn1 : BitVec.ofNat 64 narrBase + 1#64 = BitVec.ofNat 64 (narrBase + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hp4 : BitVec.ofNat 64 pidx + 4#64 = BitVec.ofNat 64 (4 + pidx) := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  -- Phase 1: Left guard
  have hsubL : CodeAt signImage 0x2140#64 mdBlkJ1LPre := md_code_sub (lo := 124) (len := 29) (by decide)
  have hoblL : mdSymJ1LPre.res.obligs s := by
    have hv32 := bv_spM_off_valid spM 32 hspHi hspAl (by decide) (by decide)
    have hvL0 := bv_ebuf_off_valid (2 * pidx) 0 (by omega) (by decide) (by decide)
    have hvL8 := bv_ebuf_off_valid (2 * pidx) 8 (by omega) (by decide) (by decide)
    have hvL16 := bv_ebuf_off_valid (2 * pidx) 16 (by omega) (by decide) (by decide)
    simp only [Result.obligs, mdSymJ1LPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp, hx20, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      bv_two_pidx pidx (by omega),
      bv_ebuf_idx_off (2 * pidx) 0 (by omega) (by decide),
      bv_ebuf_idx_off (2 * pidx) 8 (by omega) (by decide),
      bv_ebuf_idx_off (2 * pidx) 16 (by omega) (by decide)]
    simp only [hv32, hvL0, hvL8, hvL16, true_and, and_true]
  have hstL0 : Steps signImage s 29 29 (mdSymJ1LPre.res.st.toState s (mdSymJ1LPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound mdSymJ1LPre hsubL s hpc hoblL) rfl rfl
  set u1 := mdSymJ1LPre.res.st.toState s (mdSymJ1LPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x21b4#64 := by simp only [hu1, SymState.toState_pc, mdSymJ1LPre.res, E.eval]
  have hregs01 : RegsPreserved tmJ1InnerClob s u1 := SymState.regsPreserved mdPresJ1LPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil mdNilJ1LPre s _
  have hjalL := md_jal_ra_at (lo := 153) (w := 0x8e5ff0ef#32) (off := 0x1ff8e4#21) (by decide) rfl rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ff8e4#21) with hu2
  have hu2pc : u2.pc = SG_PC_fts_guard_opt := by
    change u1.pc + signExtend21 0x1ff8e4#21 = SG_PC_fts_guard_opt; rw [hu1pc, SG_PC_fts_guard_opt]; decide
  have hu2reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (if decide (who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx) then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx9, hx19, hx20, show (1#64 : Word).toNat % 64 = 1 from rfl,
      bv_two_pidx pidx (by omega)]
    rw [hbL]
    change (if BitVec.ult ((BitVec.ofNat 64 ((leafT / 2) ^^^ 1) ^^^ BitVec.ofNat 64 (2 * pidx)) |||
        (BitVec.ofNat 64 who ^^^ BitVec.ofNat 64 whoT)) 1#64 then 1#64 else 0#64) = _
    rw [bv_ult_or_one_eq (by omega) (by omega) (by omega) (by omega)]
    by_cases h1 : who = whoT <;> by_cases h2 : (leafT / 2) ^^^ 1 = 2 * pidx <;> simp [h1, h2]
  have hfgL := ftsGuardOpt_wire_spec rowS 1 who (2 * pidx) pos PHYS_MID_1 (cw 1) (narrBase + 1)
    false (decide (who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx)) lt
    (by omega) (by decide) hwho (by omega) (by decide) (by unfold PHYS_MID_1; omega) (by omega)
    spM (by omega) (by omega) hspAl u2 hu2pc
    (by rw [hu2reg .x2 (by decide), hregs01 .x2 (by decide), hsp])
    (by rw [hu2reg .x10 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get,
          E.eval, BinOp.eval, hx19, hx20, hx22,
          show (1#64 : Word).toNat % 64 = 1 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl,
          show (16#64 : Word).toNat % 64 = 16 from rfl, show (26#64 : Word).toNat % 64 = 26 from rfl,
          bv_two_pidx pidx (by omega)]
        exact w0MidGuard_j1_bv rowS who (2 * pidx) (by omega) hwho (by omega))
    (by rw [hu2reg .x11 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval, hx4])
    (by rw [hu2reg .x12 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
    (by rw [hu2reg .x13 (by decide), hu1_13])
    (by rw [hu2reg .x14 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval,
          hx20, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_two_pidx pidx (by omega), bv_ebuf_idx_off (2 * pidx) 0 (by omega) (by decide)]; simpa [BitVec.add_zero] using hlt.1)
    (by rw [hu2reg .x15 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval,
          hx20, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_two_pidx pidx (by omega), bv_ebuf_idx_off (2 * pidx) 8 (by omega) (by decide)]; exact hlt.2.1)
    (by rw [hu2reg .x16 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval,
          hx20, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_two_pidx pidx (by omega), bv_ebuf_idx_off (2 * pidx) 16 (by omega) (by decide)]; exact hlt.2.2)
    (by rw [hu2reg .x17 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
    (by rw [hu2reg .x5 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval,
          hx18, hpk, show (8#64 : Word).toNat % 64 = 8 from rfl]; simpa using hcw1ext)
    (by rw [hu2reg .x6 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval, hsp, hfr32, hn1])
  have hRunL : SimRun signImage s
      (ftsGuardWithSave pos rowS 1 who (2 * pidx) PHYS_MID_1 false
        (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx then some (cw 1) else none) lt) 286
      (fun u3 gL c =>
        (u3.pc = 0x21b8#64 ∧
         u3.getReg .x2 = spM ∧ u3.getReg .x4 = BitVec.ofNat 64 pos ∧
         u3.getReg .x8 = BitVec.ofNat 64 leafT ∧ u3.getReg .x9 = BitVec.ofNat 64 whoT ∧
         u3.getReg .x18 = s.getReg .x18 ∧ u3.getReg .x19 = BitVec.ofNat 64 who ∧
         u3.getReg .x20 = BitVec.ofNat 64 pidx ∧ u3.getReg .x21 = BitVec.ofNat 64 (2 * pidx) ∧
         u3.getReg .x22 = BitVec.ofNat 64 rowS ∧
         u3.getReg .x14 = nodeLo0 gL.1 ∧ u3.getReg .x15 = nodeLo1 gL.1 ∧
         u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gL.1) ∧
         InChain gL.1 ∧ (∀ m, gL.2 = some m → InChain m) ∧
         RegsPreserved tmJ1InnerClob s u3 ∧
         (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx then ∃ mid, gL.2 = some mid ∧ NarrSlotAt u3 (narrBase + 1) mid else gL.2 = none) ∧
         MemEqOutside
           (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u3) ∧
        c.steps ≤ 286 ∧ c.cycles ≤ 300 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7) := by
    have hst02 : Steps signImage s 30 30 u2 := Steps.of_eq (hstL0.trans hjalL) rfl rfl
    have hfgL' := SimRun.steps_then hst02 hfgL
    simp only [decide_eq_true_eq] at hfgL'
    refine hfgL'.conseq (by decide) ?_
    rintro u3 gL c ⟨c', ⟨hu3pc, hu3_14, hu3_15, hu3_16, _, hchL, hregsFG, hmemFG, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
    have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 (2 * pidx) := by
      simp only [hu1, SymState.toState_getReg, mdSymJ1LPre.res, RegFile.get, E.eval, BinOp.eval,
        hx20, show (1#64 : Word).toNat % 64 = 1 from rfl, bv_two_pidx pidx (by omega)]
    have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2reg r (by intro h; subst h; simp at hr)
    have hfgSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
    have hregs03 : RegsPreserved tmJ1InnerClob s u3 :=
      hregs01.trans (hu2p.trans hregsFG (by unfold tmJ1InnerClob tmInnerClob; decide) hfgSub) (fun _ h => h) (fun _ h => h)
    have hu3pc' : u3.pc = 0x21b8#64 := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
    have hchL' := hchL trivial hltCh
    have hmem23 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01 a]
    refine ⟨⟨hu3pc',
      (hregs03 .x2 (by decide)).trans hsp, (hregs03 .x4 (by decide)).trans hx4,
      (hregs03 .x8 (by decide)).trans hx8, (hregs03 .x9 (by decide)).trans hx9,
      hregs03 .x18 (by decide), (hregs03 .x19 (by decide)).trans hx19,
      (hregs03 .x20 (by decide)).trans hx20,
      (hregsFG .x21 (by decide)).trans ((hu2reg .x21 (by decide)).trans hu1_21),
      (hregs03 .x22 (by decide)).trans hx22,
      hu3_14, hu3_15, hu3_16, hchL'.1, hchL'.2, hregs03, ?_, ?_⟩,
      by simp [ExecCost.add]; unfold PHYS_MID_1 at hst; omega,
      by simp [ExecCost.add]; unfold PHYS_MID_1 at hcyc; omega,
      by simp [ExecCost.add, hblk, PHYS_MID_1], by simp [ExecCost.add, hcal, PHYS_MID_1]⟩
    · split_ifs at hmemFG ⊢; exact hmemFG.1; exact hmemFG.1
    · split_ifs at hmemFG ⊢ <;> (intro a ha; rw [hmemFG.2 a ha, hmem23 a])
  -- Phase 2: Right guard + Merge + Store
  rw [ftsMergePairM_if_eq]
  refine (simRun_bind_cost hRunL (m₂ := 354) (y₂ := 370 + 8 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 8) (k₂ := 8)
    (Q := fun t (res : Node × Option Node) =>
      t.pc = (if pidx + 1 < 2 then 0x2140#64 else 0x22b4#64) ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 who ∧
      t.getReg .x20 = BitVec.ofNat 64 (pidx + 1) ∧ t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmPairClob s t ∧ InChain res.1 ∧ EbufSlotAt t (4 + pidx) res.1 ∧
      (if who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) then
         ∃ n1, res.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt t (narrBase + 1) n1
       else res.2 = none) ∧
      MemEqOutside
        (if who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) then
           [(0x1000, 0x1040), (0x1200, 0x1220),
            (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32),
            (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32),
            (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32)]) s t)
    fun u3 gL ⟨hu3pc, hu3_2, hu3_4, hu3_8, hu3_9, hu3_18, hu3_19, hu3_20, hu3_21, hu3_22,
        hu3_14, hu3_15, hu3_16, hchL1, hchL2, hregs03, hsaveL, hmem03⟩ => by
      have hu3_fr32 : u3.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase := by
        have ha : (spM + 32#64).toNat = spM.toNat + 32 := by
          rw [BitVec.toNat_add, show (32#64 : Word).toNat = 32 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
        rw [hmem03 _ (by intro rng hr; split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)), hfr32]
      have hu3_rt : EbufSlotAt u3 (2 * pidx + 1) rt := by
        refine ebufSlotAt_of_frame hrt hmem03 (fun rng hr => ?_) (by omega)
        split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
      have hsubR : CodeAt signImage 0x21b8#64 mdBlkJ1RPre := md_code_sub (lo := 154) (len := 32) (by decide)
      have hoblR : mdSymJ1RPre.res.obligs u3 := by
        have hv32 := bv_spM_off_valid spM 32 hspHi hspAl (by decide) (by decide)
        have hvR0 := bv_ebuf_off_valid (2 * pidx + 1) 0 (by omega) (by decide) (by decide)
        have hvR8 := bv_ebuf_off_valid (2 * pidx + 1) 8 (by omega) (by decide) (by decide)
        have hvR16 := bv_ebuf_off_valid (2 * pidx + 1) 16 (by omega) (by decide) (by decide)
        simp only [Result.obligs, mdSymJ1RPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu3_2, hu3_21, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_two_pidx_add1 pidx (by omega),
          bv_ebuf_idx_off (2 * pidx + 1) 0 (by omega) (by decide),
          bv_ebuf_idx_off (2 * pidx + 1) 8 (by omega) (by decide),
          bv_ebuf_idx_off (2 * pidx + 1) 16 (by omega) (by decide)]
        simp only [hv32, hvR0, hvR8, hvR16, true_and, and_true]
      have hstR0 : Steps signImage u3 32 32 (mdSymJ1RPre.res.st.toState u3 (mdSymJ1RPre.res.pc.eval u3)) :=
        Steps.of_eq (symRun_sound mdSymJ1RPre hsubR u3 hu3pc hoblR) rfl rfl
      set u4 := mdSymJ1RPre.res.st.toState u3 (mdSymJ1RPre.res.pc.eval u3) with hu4
      have hu4pc : u4.pc = 0x2238#64 := by simp only [hu4, SymState.toState_pc, mdSymJ1RPre.res, E.eval]
      have hregs34 : RegsPreserved tmJ1InnerClob u3 u4 := SymState.regsPreserved mdPresJ1RPre u3 _
      have hmem34 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil mdNilJ1RPre u3 _
      have hjalR := md_jal_ra_at (lo := 186) (w := 0x861ff0ef#32) (off := 0x1ff860#21) (by decide) rfl rfl u4 hu4pc
      set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ff860#21) with hu5
      have hu5pc : u5.pc = SG_PC_fts_guard_opt := by
        change u4.pc + signExtend21 0x1ff860#21 = SG_PC_fts_guard_opt; rw [hu4pc, SG_PC_fts_guard_opt]; decide
      have hu5reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
        rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 (if decide (who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1) then 1 else 0) := by
        simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval,
          hu3_8, hu3_9, hu3_19, hu3_21, show (1#64 : Word).toNat % 64 = 1 from rfl,
          bv_two_pidx_add1 pidx (by omega)]
        rw [hbL]
        change (if BitVec.ult ((BitVec.ofNat 64 ((leafT / 2) ^^^ 1) ^^^ BitVec.ofNat 64 (2 * pidx + 1)) |||
            (BitVec.ofNat 64 who ^^^ BitVec.ofNat 64 whoT)) 1#64 then 1#64 else 0#64) = _
        rw [bv_ult_or_one_eq (by omega) (by omega) (by omega) (by omega)]
        by_cases h1 : who = whoT <;> by_cases h2 : (leafT / 2) ^^^ 1 = 2 * pidx + 1 <;> simp [h1, h2]
      have hfgR := ftsGuardOpt_wire_spec rowS 1 who (2 * pidx + 1) pos PHYS_MID_1 (cw 1) (narrBase + 1)
        false (decide (who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1)) rt
        (by omega) (by decide) hwho (by omega) (by decide) (by unfold PHYS_MID_1; omega) (by omega)
        spM (by omega) (by omega) hspAl u5 hu5pc
        (by rw [hu5reg .x2 (by decide), hregs34 .x2 (by decide), hu3_2])
        (by rw [hu5reg .x10 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get,
              E.eval, BinOp.eval, hu3_19, hu3_21, hu3_22,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
              show (26#64 : Word).toNat % 64 = 26 from rfl, bv_two_pidx_add1 pidx (by omega)]
            exact w0MidGuard_j1_bv rowS who (2 * pidx + 1) (by omega) hwho (by omega))
        (by rw [hu5reg .x11 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_4])
        (by rw [hu5reg .x12 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu5reg .x13 (by decide), hu4_13])
        (by rw [hu5reg .x14 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_21, show (5#64 : Word).toNat % 64 = 5 from rfl, bv_two_pidx_add1 pidx (by omega),
              bv_ebuf_idx_off (2 * pidx + 1) 0 (by omega) (by decide)]; simpa [BitVec.add_zero] using hu3_rt.1)
        (by rw [hu5reg .x15 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_21, show (5#64 : Word).toNat % 64 = 5 from rfl, bv_two_pidx_add1 pidx (by omega),
              bv_ebuf_idx_off (2 * pidx + 1) 8 (by omega) (by decide)]; exact hu3_rt.2.1)
        (by rw [hu5reg .x16 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_21, show (5#64 : Word).toNat % 64 = 5 from rfl, bv_two_pidx_add1 pidx (by omega),
              bv_ebuf_idx_off (2 * pidx + 1) 16 (by omega) (by decide)]; exact hu3_rt.2.2)
        (by rw [hu5reg .x17 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu5reg .x5 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval,
              hu3_18, hx18, hpk, show (8#64 : Word).toNat % 64 = 8 from rfl]; simpa using hcw1ext)
        (by rw [hu5reg .x6 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_2, hu3_fr32, hn1])
      have hRunR : SimRun signImage u3
          (ftsGuardWithSave pos rowS 1 who (2 * pidx + 1) PHYS_MID_1 false
            (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1 then some (cw 1) else none) rt) 289
          (fun u6 gR c =>
            (u6.pc = 0x223c#64 ∧
             u6.getReg .x24 = nodeLo0 gL.1 ∧ u6.getReg .x25 = nodeLo1 gL.1 ∧
             u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL.1) ∧
             u6.getReg .x14 = nodeLo0 gR.1 ∧ u6.getReg .x15 = nodeLo1 gR.1 ∧
             u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR.1) ∧
             InChain gR.1 ∧ (∀ m, gR.2 = some m → InChain m) ∧
             RegsPreserved tmJ1InnerClob u3 u6 ∧
             (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1 then ∃ mid, gR.2 = some mid ∧ NarrSlotAt u6 (narrBase + 1) mid else gR.2 = none) ∧
             MemEqOutside
               (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1 then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]) u3 u6) ∧
            c.steps ≤ 289 ∧ c.cycles ≤ 303 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7) := by
        have hst35 : Steps signImage u3 33 33 u5 := Steps.of_eq (hstR0.trans hjalR) rfl rfl
        have hfgR' := SimRun.steps_then hst35 hfgR
        simp only [decide_eq_true_eq] at hfgR'
        refine hfgR'.conseq (by decide) ?_
        rintro u6 gR c ⟨c', ⟨hu6pc, hu6_14, hu6_15, hu6_16, _, hchR, hregsFG, hmemFG, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
        have hu4_24 : u4.getReg .x24 = nodeLo0 gL.1 := by
          simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_14]
        have hu4_25 : u4.getReg .x25 = nodeLo1 gL.1 := by
          simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_15]
        have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL.1) := by
          simp only [hu4, SymState.toState_getReg, mdSymJ1RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_16]
        have hu5p : RegsPreserved [.x1] u4 u5 := fun r hr => hu5reg r (by intro h; subst h; simp at hr)
        have hfgSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
        have hregs36 : RegsPreserved tmJ1InnerClob u3 u6 :=
          hregs34.trans (hu5p.trans hregsFG (by unfold tmJ1InnerClob tmInnerClob; decide) hfgSub) (fun _ h => h) (fun _ h => h)
        have hu6pc' : u6.pc = 0x223c#64 := by
          rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
        have hchR' := hchR trivial hrtCh
        have hmem35 : ∀ a, u5.getMem a = u3.getMem a := fun a => by
          rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34 a]
        refine ⟨⟨hu6pc',
          (hregsFG .x24 (by decide)).trans ((hu5reg .x24 (by decide)).trans hu4_24),
          (hregsFG .x25 (by decide)).trans ((hu5reg .x25 (by decide)).trans hu4_25),
          (hregsFG .x26 (by decide)).trans ((hu5reg .x26 (by decide)).trans hu4_26),
          hu6_14, hu6_15, hu6_16, hchR'.1, hchR'.2, hregs36, ?_, ?_⟩,
          by simp [ExecCost.add]; unfold PHYS_MID_1 at hst; omega,
          by simp [ExecCost.add]; unfold PHYS_MID_1 at hcyc; omega,
          by simp [ExecCost.add, hblk, PHYS_MID_1], by simp [ExecCost.add, hcal, PHYS_MID_1]⟩
        · split_ifs at hmemFG ⊢; exact hmemFG.1; exact hmemFG.1
        · split_ifs at hmemFG ⊢ <;> (intro a ha; rw [hmemFG.2 a ha, hmem35 a])
      refine simRun_bind_cost hRunR (m₂ := 65) (y₂ := 67 + ORACLE_QUERY_RISCV_CYCLES) (b₂ := 1) (k₂ := 1)
        fun u6 gR ⟨hu6pc, hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, _, hchR2, hregs36, hsaveR, hmem36⟩ => by
        have hsubP : CodeAt signImage 0x223c#64 mdBlkJ1PairPre := md_code_sub (lo := 187) (len := 15) (by decide)
        have hstP : Steps signImage u6 15 15 (mdSymJ1PairPre.res.st.toState u6 (mdSymJ1PairPre.res.pc.eval u6)) :=
          Steps.of_eq (symRun_sound mdSymJ1PairPre hsubP u6 hu6pc trivial) rfl rfl
        set u7 := mdSymJ1PairPre.res.st.toState u6 (mdSymJ1PairPre.res.pc.eval u6) with hu7
        have hu7pc : u7.pc = 0x2278#64 := by simp only [hu7, SymState.toState_pc, mdSymJ1PairPre.res, E.eval]
        have hregs67 : RegsPreserved tmInnerClob u6 u7 := SymState.regsPreserved mdPresJ1PairPre u6 _
        have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil mdNilJ1PairPre u6 _
        have hu6_4 : u6.getReg .x4 = BitVec.ofNat 64 pos := (hregs36 .x4 (by decide)).trans hu3_4
        have hu6_19 : u6.getReg .x19 = BitVec.ofNat 64 who := (hregs36 .x19 (by decide)).trans hu3_19
        have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 pidx := (hregs36 .x20 (by decide)).trans hu3_20
        have hu6_22 : u6.getReg .x22 = BitVec.ofNat 64 rowS := (hregs36 .x22 (by decide)).trans hu3_22
        have hmt := mdMergeTail_spec 202 205 (by decide) (by decide)
          0xa00ff0ef#32 0x1ff200#21 rfl rfl (by decide)
          0x8fcff0ef#32 0x1ff0fc#21 rfl rfl (by decide)
          false 2
          (w0FtsNode rowS 1 who pidx) pos (by unfold w0FtsNode TAG_FTS_NODE; omega) gL.1 gR.1 u7 hu7pc
          (fun ua hua _ => by
            have hsubHA : CodeAt signImage 0x227c#64 mdBlkJ1HoutArgs := md_code_sub (lo := 203) (len := 2) (by decide)
            exact ⟨mdSymJ1HoutArgs.res.st.toState ua (mdSymJ1HoutArgs.res.pc.eval ua),
              Steps.of_eq (symRun_sound mdSymJ1HoutArgs hsubHA ua hua trivial) rfl rfl,
              by simp only [SymState.toState_pc, mdSymJ1HoutArgs.res, E.eval],
              by simp only [SymState.toState_getReg, mdSymJ1HoutArgs.res, RegFile.get, E.eval, BinOp.eval]; rfl,
              by simp only [SymState.toState_getReg, mdSymJ1HoutArgs.res, RegFile.get, E.eval, BinOp.eval],
              SymState.regsPreserved mdPresJ1HoutArgs ua _,
              SymState.memEq_of_nil mdNilJ1HoutArgs ua _⟩)
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval,
                hu6_22, hu6_19, hu6_20, show (8#64 : Word).toNat % 64 = 8 from rfl,
                show (24#64 : Word).toNat % 64 = 24 from rfl, show (36#64 : Word).toNat % 64 = 36 from rfl]
              exact w0MidNode_j1_bv rowS who pidx (by omega) hwho (by omega))
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_4])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_24])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_25])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_26])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_14])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_15])
          (by simp only [hu7, SymState.toState_getReg, mdSymJ1PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_16])
        rw [pairQuery_eq_wireFtsNode] at hmt
        have hRunM := simRun_steps_then_cost hstP hmt
        refine simRun_bind_cost hRunM (m₂ := 11) (y₂ := 11) (b₂ := 0) (k₂ := 0)
          fun u8 ans ⟨hu8pc, hu8_14, hu8_15, hu8_16, hregs78, hmem78⟩ => by
          have hregs68 : RegsPreserved tmInnerClob u6 u8 := hregs67.trans hregs78 (fun _ h => h) (fun _ h => h)
          have hu8_20 : u8.getReg .x20 = BitVec.ofNat 64 pidx := (hregs68 .x20 (by decide)).trans hu6_20
          have hsubS : CodeAt signImage 0x2288#64 mdBlkJ1StoreLoop := md_code_sub (lo := 206) (len := 11) (by decide)
          have hoblS : mdSymJ1StoreLoop.res.obligs u8 := by
            have hv0 := bv_ebuf_off_valid (4 + pidx) 0 (by omega) (by decide) (by decide)
            have hv8 := bv_ebuf_off_valid (4 + pidx) 8 (by omega) (by decide) (by decide)
            have hv16 := bv_ebuf_off_valid (4 + pidx) 16 (by omega) (by decide) (by decide)
            simp only [Result.obligs, mdSymJ1StoreLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu8_20, hp4, show (5#64 : Word).toNat % 64 = 5 from rfl,
              bv_ebuf_idx_off (4 + pidx) 0 (by omega) (by decide),
              bv_ebuf_idx_off (4 + pidx) 8 (by omega) (by decide),
              bv_ebuf_idx_off (4 + pidx) 16 (by omega) (by decide)]
            simp only [hv0, hv8, hv16, true_and, and_true]
          have hstS : Steps signImage u8 11 11 (mdSymJ1StoreLoop.res.st.toState u8 (mdSymJ1StoreLoop.res.pc.eval u8)) :=
            Steps.of_eq (symRun_sound mdSymJ1StoreLoop hsubS u8 hu8pc hoblS) rfl rfl
          set t := mdSymJ1StoreLoop.res.st.toState u8 (mdSymJ1StoreLoop.res.pc.eval u8) with ht
          have hregs8t : RegsPreserved tmPairClob u8 t := SymState.regsPreserved mdPresJ1StoreLoop u8 _
          have hregs0t : RegsPreserved tmPairClob s t := by
            have h1 : RegsPreserved tmPairClob s u6 :=
              hregs03.trans hregs36 (by unfold tmPairClob; decide) (by unfold tmPairClob; decide)
            have h2 : RegsPreserved tmPairClob u6 u8 :=
              hregs68.mono (by unfold tmPairClob tmJ1InnerClob tmInnerClob; decide)
            exact (h1.trans h2 (fun _ h => h) (fun _ h => h)).trans hregs8t (fun _ h => h) (fun _ h => h)
          have hmem8t : MemEqOutside [(0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32)] u8 t :=
            SymState.memEqOutside _ _ (by
              intro kv hkv addr had
              have hdisj := had (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32) List.mem_cons_self
              simp only [mdSymJ1StoreLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl | rfl <;>
                (simp only [Addr.eval, E.eval, BinOp.eval, hu8_20, hp4, show (5#64 : Word).toNat % 64 = 5 from rfl,
                   bv_ebuf_idx_off (4 + pidx) 0 (by omega) (by decide),
                   bv_ebuf_idx_off (4 + pidx) 8 (by omega) (by decide),
                   bv_ebuf_idx_off (4 + pidx) 16 (by omega) (by decide)]
                 intro heq; have h := congrArg BitVec.toNat heq
                 rw [ebufAddr_add_toNat (4 + pidx) _ (by omega) (by decide)] at h; omega))
          have hmem0t : MemEqOutside
              (if who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) then
                 [(0x1000, 0x1040), (0x1200, 0x1220),
                  (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32),
                  (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32),
                  (spM.toNat - 48, spM.toNat)]
               else [(0x1000, 0x1040), (0x1200, 0x1220),
                     (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32)]) s t := by
            intro a ha
            have ha8t : a.toNat < 0x1400 + 32 * (4 + pidx) ∨ 0x1400 + 32 * (4 + pidx) + 32 ≤ a.toNat := by
              split_ifs at ha <;> exact ha (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32) (by simp)
            have ha78 : ∀ r ∈ [(0x1000, 0x1040), (0x1200, 0x1220)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr; split_ifs at ha <;> exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
            rw [hmem8t a (by intro r hr; simp at hr; subst hr; exact ha8t), hmem78 a ha78, hmem67 a]
            have ha36 : ∀ r ∈ (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1 then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              by_cases hR : who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1
              · simp only [eq_true hR, ↓reduceIte] at hr
                have hOR : who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) := ⟨hR.1, Or.inr hR.2⟩
                simp only [eq_true hOR, ↓reduceIte] at ha
                exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
              · simp only [hR, ↓reduceIte] at hr; exact ha78 r hr
            have ha03 : ∀ r ∈ (if who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * (narrBase + 1), 0x2000 + 32 * (narrBase + 1) + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              by_cases hL : who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx
              · simp only [eq_true hL, ↓reduceIte] at hr
                have hOR : who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) := ⟨hL.1, Or.inl hL.2⟩
                simp only [eq_true hOR, ↓reduceIte] at ha
                exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
              · simp only [hL, ↓reduceIte] at hr; exact ha78 r hr
            rw [hmem36 a ha36, hmem03 a ha03]
          have hadd1 : BitVec.ofNat 64 pidx + 1#64 = BitVec.ofNat 64 (pidx + 1) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          have htpc : t.pc = if pidx + 1 < 2 then 0x2140#64 else 0x22b4#64 := by
            simp only [ht, SymState.toState_pc, mdSymJ1StoreLoop.res, E.eval, CmpOp.eval, BinOp.eval, hu8_20, hadd1,
              show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ult_nat_iff (a := pidx + 1) (b := 2) (by omega) (by decide)]
            by_cases hlt2 : pidx + 1 < 2 <;> simp [hlt2]
          have ht20 : t.getReg .x20 = BitVec.ofNat 64 (pidx + 1) := by
            simp only [ht, SymState.toState_getReg, mdSymJ1StoreLoop.res, RegFile.get, E.eval, BinOp.eval, hu8_20, hadd1]
          have hne08 : ebufAddr (4 + pidx) ≠ ebufAddr (4 + pidx) + 8#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [ebufAddr_add_toNat (4 + pidx) 8 (by omega) (by decide), show (ebufAddr (4 + pidx)).toNat = 0x1400 + 32 * (4 + pidx) from by simpa [BitVec.add_zero] using ebufAddr_add_toNat (4 + pidx) 0 (by omega) (by decide)] at this; omega
          have hne016 : ebufAddr (4 + pidx) ≠ ebufAddr (4 + pidx) + 16#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [ebufAddr_add_toNat (4 + pidx) 16 (by omega) (by decide), show (ebufAddr (4 + pidx)).toNat = 0x1400 + 32 * (4 + pidx) from by simpa [BitVec.add_zero] using ebufAddr_add_toNat (4 + pidx) 0 (by omega) (by decide)] at this; omega
          have hne816 : ebufAddr (4 + pidx) + 8#64 ≠ ebufAddr (4 + pidx) + 16#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [ebufAddr_add_toNat (4 + pidx) 8 (by omega) (by decide), ebufAddr_add_toNat (4 + pidx) 16 (by omega) (by decide)] at this; omega
          have htebuf : EbufSlotAt t (4 + pidx) (chainNodeOf ans) := by
            refine ⟨?_, ?_, ?_⟩
            · simp only [ht, SymState.toState_getMem, mdSymJ1StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_20, hp4, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_ebuf_idx_off (4 + pidx) 0 (by omega) (by decide),
                bv_ebuf_idx_off (4 + pidx) 8 (by omega) (by decide),
                bv_ebuf_idx_off (4 + pidx) 16 (by omega) (by decide), BitVec.add_zero,
                hne08, hne016, ite_false, ite_true]; exact hu8_14
            · simp only [ht, SymState.toState_getMem, mdSymJ1StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_20, hp4, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_ebuf_idx_off (4 + pidx) 0 (by omega) (by decide),
                bv_ebuf_idx_off (4 + pidx) 8 (by omega) (by decide),
                bv_ebuf_idx_off (4 + pidx) 16 (by omega) (by decide), BitVec.add_zero,
                hne816, ite_false, ite_true]; exact hu8_15
            · simp only [ht, SymState.toState_getMem, mdSymJ1StoreLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_20, hp4, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_ebuf_idx_off (4 + pidx) 0 (by omega) (by decide),
                bv_ebuf_idx_off (4 + pidx) 8 (by omega) (by decide),
                bv_ebuf_idx_off (4 + pidx) 16 (by omega) (by decide), BitVec.add_zero, ite_true]; exact hu8_16
          have hmem6t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1400 + 32 * (4 + pidx), 0x1400 + 32 * (4 + pidx) + 32)] u6 t :=
            fun a ha => by
              rw [hmem8t a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
                  hmem78 a (fun r hr => ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)),
                  hmem67 a]
          have hsaveOR : if who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) then
              ∃ n1, gL.2.or gR.2 = some n1 ∧ InChain n1 ∧ NarrSlotAt t (narrBase + 1) n1
            else gL.2.or gR.2 = none := by
            by_cases hL : who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx
            · have hR : ¬(who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1) := by omega
              have hOR : who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) := ⟨hL.1, Or.inl hL.2⟩
              simp only [eq_true hL, eq_false hR, eq_true hOR, ↓reduceIte] at hsaveL hsaveR hmem36 ⊢
              obtain ⟨mid, hmid, hns3⟩ := hsaveL
              have hns6 : NarrSlotAt u6 (narrBase + 1) mid := narrSlotAt_of_frame hns3 hmem36
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega) (by omega)
              have hnst : NarrSlotAt t (narrBase + 1) mid := narrSlotAt_of_frame hns6 hmem6t
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega) (by omega)
              exact ⟨mid, by simp [hmid, Option.or], hchL2 mid hmid, hnst⟩
            · by_cases hR : who = whoT ∧ (leafT / 2) ^^^ 1 = 2 * pidx + 1
              · have hOR : who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1) := ⟨hR.1, Or.inr hR.2⟩
                simp only [eq_false hL, eq_true hR, eq_true hOR, ↓reduceIte] at hsaveL hsaveR ⊢
                obtain ⟨mid, hmid, hns6⟩ := hsaveR
                have hnst : NarrSlotAt t (narrBase + 1) mid := narrSlotAt_of_frame hns6 hmem6t
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega) (by omega)
                exact ⟨mid, by simp [hsaveL, hmid, Option.or], hchR2 mid hmid, hnst⟩
              · have hOR : ¬(who = whoT ∧ ((leafT / 2) ^^^ 1 = 2 * pidx ∨ (leafT / 2) ^^^ 1 = 2 * pidx + 1)) := by
                  rintro ⟨hw, h1 | h2⟩; exact hL ⟨hw, h1⟩; exact hR ⟨hw, h2⟩
                simp only [eq_false hL, eq_false hR, eq_false hOR, ↓reduceIte] at hsaveL hsaveR ⊢
                simp [hsaveL, hsaveR, Option.or]
          exact simRun_of_steps_val_post (chainNodeOf ans, gL.2.or gR.2) hstS
            ⟨htpc, (hregs0t .x2 (by decide)).trans hsp, (hregs0t .x4 (by decide)).trans hx4,
             (hregs0t .x8 (by decide)).trans hx8, (hregs0t .x9 (by decide)).trans hx9,
             hregs0t .x18 (by decide), (hregs0t .x19 (by decide)).trans hx19, ht20,
             (hregs0t .x22 (by decide)).trans hx22, hregs0t,
             inChain_chainNodeOf ans, htebuf, hsaveOR, hmem0t⟩)

/-- `j = 0` root merge (`0x22b4#64` -> `0x1fc8#64` if `who + 1 < wS` else `0x23dc#64`). -/
theorem mdJ0_spec
    (pos rowS wS whoT leafT who narrBase : Nat) (dstUseRcur : Bool)
    (cw : Cw3) (e4 e5 : Node)
    (hpos : pos < 2 ^ 37) (hrow : rowS < 16) (hwS : wS ≤ 512) (hwhoT : whoT < 512) (hleafT : leafT < 8)
    (hwho : who < wS) (hnarr : narrBase + 3 ≤ 180)
    (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 7)
    (he4Ch : InChain e4) (he5Ch : InChain e5)
    (spM : Word) (hspLo : 0x10000 + 48 ≤ spM.toNat) (hspHi : spM.toNat + 48 ≤ RODATA_LO) (hspAl : spM.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = 0x22b4#64) (hsp : s.getReg .x2 = spM)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos) (hx8 : s.getReg .x8 = BitVec.ofNat 64 leafT)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 whoT)
    (hx18 : s.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 who)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 rowS)
    (hfr16 : s.getMem (spM + 16#64) = rowBuf dstUseRcur)
    (hfr24 : s.getMem (spM + 24#64) = BitVec.ofNat 64 wS)
    (hfr32 : s.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase)
    (he4 : EbufSlotAt s 4 e4) (he5 : EbufSlotAt s 5 e5) :
    SimRun signImage s
      (ftsMergePairM pos rowS 0 who 0 PHYS_MID_0 (decide (rowS = 0))
        (if who = whoT then some ((leafT / 4) ^^^ 1, cw 0) else none) e4 e5) 621
      (fun t res c =>
        (t.pc = (if who + 1 < wS then 0x1fc8#64 else 0x23dc#64) ∧
         t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
         t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
         t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
         t.getReg .x22 = BitVec.ofNat 64 rowS ∧
         RegsPreserved tmClob s t ∧
         (if rowS = 0 then InMerkle res.1 else InChain res.1) ∧
         BufSlotAt t (rowBuf dstUseRcur) who res.1 ∧
         (if who = whoT then ∃ n0, res.2 = some n0 ∧ InChain n0 ∧ NarrSlotAt t (narrBase + 2) n0 else res.2 = none) ∧
         MemEqOutside
           (if who = whoT then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32),
               (0x2000 + 32 * (narrBase + 2), 0x2000 + 32 * (narrBase + 2) + 32),
               (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220),
                  ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32)]) s t) ∧
        c.steps ≤ 621 ∧ c.cycles ≤ 651 + 15 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 15 ∧ c.calls = 15) := by
  have hpk := packCw3_zeroExtend cw (by omega) (by omega) (by omega)
  have hcw0ext := cw3_byte_extract cw (by omega) (by omega) (by omega) 0 (by decide)
  have hldiv : leafT / 4 < 2 := by omega
  have hleafXor : (leafT / 4) ^^^ 1 < 2 := Nat.xor_lt_two_pow hldiv (by decide : 1 < 2 ^ 1)
  have hbL : (BitVec.ofNat 64 leafT >>> 2) ^^^ 1#64 = BitVec.ofNat 64 ((leafT / 4) ^^^ 1) := by
    rw [bv_shr_ofNat (by omega), show (2 : Nat) ^ 2 = 4 from rfl, bv_xor_one_ofNat (by omega)]
  have hbR : (BitVec.ofNat 64 leafT >>> 2) = BitVec.ofNat 64 (leafT / 4) := by
    rw [bv_shr_ofNat (by omega), show (2 : Nat) ^ 2 = 4 from rfl]
  have hn2 : BitVec.ofNat 64 narrBase + 2#64 = BitVec.ofNat 64 (narrBase + 2) := by
    rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
  have he4a : ebufAddr 4 = 0x1480#64 := rfl
  have he5a : ebufAddr 5 = 0x14a0#64 := rfl
  -- Phase 1: Left guard (`e4`)
  have hsubL : CodeAt signImage 0x22b4#64 mdBlkJ0LPre := md_code_sub (lo := 217) (len := 21) (by decide)
  have hoblL : mdSymJ0LPre.res.obligs s := by
    have hv32 := bv_spM_off_valid spM 32 hspHi hspAl (by decide) (by decide)
    simp only [Result.obligs, mdSymJ0LPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp,
      hv32, true_and, and_true]
  have hstL0 : Steps signImage s 21 21 (mdSymJ0LPre.res.st.toState s (mdSymJ0LPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound mdSymJ0LPre hsubL s hpc hoblL) rfl rfl
  set u1 := mdSymJ0LPre.res.st.toState s (mdSymJ0LPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x2308#64 := by simp only [hu1, SymState.toState_pc, mdSymJ0LPre.res, E.eval]
  have hregs01 : RegsPreserved tmInnerClob s u1 := SymState.regsPreserved mdPresJ0LPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil mdNilJ0LPre s _
  have hjalL := md_jal_ra_at (lo := 238) (w := 0xf90ff0ef#32) (off := 0x1ff790#21) (by decide) rfl rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ff790#21) with hu2
  have hu2pc : u2.pc = SG_PC_fts_guard_opt := by
    change u1.pc + signExtend21 0x1ff790#21 = SG_PC_fts_guard_opt; rw [hu1pc, SG_PC_fts_guard_opt]; decide
  have hu2reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (if decide (who = whoT ∧ (leafT / 4) ^^^ 1 = 0) then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx9, hx19, show (2#64 : Word).toNat % 64 = 2 from rfl, hbL]
    rw [← @BitVec.xor_zero 64 (BitVec.ofNat 64 ((leafT / 4) ^^^ 1)),
      show (0#64 : Word) = BitVec.ofNat 64 0 from rfl]
    change (if BitVec.ult ((BitVec.ofNat 64 ((leafT / 4) ^^^ 1) ^^^ BitVec.ofNat 64 0) |||
        (BitVec.ofNat 64 who ^^^ BitVec.ofNat 64 whoT)) 1#64 then 1#64 else 0#64) = _
    rw [bv_ult_or_one_eq (by omega) (by decide) (by omega) (by omega)]
    by_cases h1 : who = whoT <;> by_cases h2 : (leafT / 4) ^^^ 1 = 0 <;> simp [h1, h2]
  have hfgL := ftsGuardOpt_wire_spec rowS 0 who 0 pos PHYS_MID_0 (cw 0) (narrBase + 2)
    false (decide (who = whoT ∧ (leafT / 4) ^^^ 1 = 0)) e4
    (by omega) (by decide) (by omega) (by decide) (by decide) (by unfold PHYS_MID_0; omega) (by omega)
    spM (by omega) (by omega) hspAl u2 hu2pc
    (by rw [hu2reg .x2 (by decide), hregs01 .x2 (by decide), hsp])
    (by rw [hu2reg .x10 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get,
          E.eval, BinOp.eval, hx19, hx22, show (8#64 : Word).toNat % 64 = 8 from rfl,
          show (16#64 : Word).toNat % 64 = 16 from rfl]
        exact w0MidGuard_j0_0_bv rowS who (by omega) (by omega))
    (by rw [hu2reg .x11 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval, hx4])
    (by rw [hu2reg .x12 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
    (by rw [hu2reg .x13 (by decide), hu1_13])
    (by rw [hu2reg .x14 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval]; simpa [he4a] using he4.1)
    (by rw [hu2reg .x15 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval]; simpa [he4a] using he4.2.1)
    (by rw [hu2reg .x16 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval]; simpa [he4a] using he4.2.2)
    (by rw [hu2reg .x17 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
    (by rw [hu2reg .x5 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval, hx18, hpk]; simpa using hcw0ext)
    (by rw [hu2reg .x6 (by decide)]; simp only [hu1, SymState.toState_getReg, mdSymJ0LPre.res, RegFile.get, E.eval, BinOp.eval, hsp, hfr32, hn2])
  have hRunL : SimRun signImage s
      (ftsGuardWithSave pos rowS 0 who 0 PHYS_MID_0 false
        (if who = whoT ∧ (leafT / 4) ^^^ 1 = 0 then some (cw 0) else none) e4) 278
      (fun u3 gL c =>
        (u3.pc = 0x230c#64 ∧
         u3.getReg .x2 = spM ∧ u3.getReg .x4 = BitVec.ofNat 64 pos ∧
         u3.getReg .x8 = BitVec.ofNat 64 leafT ∧ u3.getReg .x9 = BitVec.ofNat 64 whoT ∧
         u3.getReg .x18 = s.getReg .x18 ∧ u3.getReg .x19 = BitVec.ofNat 64 who ∧
         u3.getReg .x22 = BitVec.ofNat 64 rowS ∧
         u3.getReg .x14 = nodeLo0 gL.1 ∧ u3.getReg .x15 = nodeLo1 gL.1 ∧
         u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gL.1) ∧
         InChain gL.1 ∧ (∀ m, gL.2 = some m → InChain m) ∧
         RegsPreserved tmInnerClob s u3 ∧
         (if who = whoT ∧ (leafT / 4) ^^^ 1 = 0 then ∃ mid, gL.2 = some mid ∧ NarrSlotAt u3 (narrBase + 2) mid else gL.2 = none) ∧
         MemEqOutside
           (if who = whoT ∧ (leafT / 4) ^^^ 1 = 0 then
              [(0x1000, 0x1040), (0x1200, 0x1220),
               (0x2000 + 32 * (narrBase + 2), 0x2000 + 32 * (narrBase + 2) + 32), (spM.toNat - 48, spM.toNat)]
            else [(0x1000, 0x1040), (0x1200, 0x1220)]) s u3) ∧
        c.steps ≤ 278 ∧ c.cycles ≤ 292 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7) := by
    have hst02 : Steps signImage s 22 22 u2 := Steps.of_eq (hstL0.trans hjalL) rfl rfl
    have hfgL' := SimRun.steps_then hst02 hfgL
    simp only [decide_eq_true_eq] at hfgL'
    refine hfgL'.conseq (by decide) ?_
    rintro u3 gL c ⟨c', ⟨hu3pc, hu3_14, hu3_15, hu3_16, _, hchL, hregsFG, hmemFG, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
    have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2reg r (by intro h; subst h; simp at hr)
    have hfgSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmInnerClob := by unfold ftsGuardOptClob tmInnerClob; decide
    have hregs03 : RegsPreserved tmInnerClob s u3 :=
      hregs01.trans (hu2p.trans hregsFG (by unfold tmInnerClob; decide) hfgSub) (fun _ h => h) (fun _ h => h)
    have hu3pc' : u3.pc = 0x230c#64 := by
      rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
    have hchL' := hchL trivial he4Ch
    have hmem23 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01 a]
    refine ⟨⟨hu3pc',
      (hregs03 .x2 (by decide)).trans hsp, (hregs03 .x4 (by decide)).trans hx4,
      (hregs03 .x8 (by decide)).trans hx8, (hregs03 .x9 (by decide)).trans hx9,
      hregs03 .x18 (by decide), (hregs03 .x19 (by decide)).trans hx19,
      (hregs03 .x22 (by decide)).trans hx22,
      hu3_14, hu3_15, hu3_16, hchL'.1, hchL'.2, hregs03, ?_, ?_⟩,
      by simp [ExecCost.add]; unfold PHYS_MID_0 at hst; omega,
      by simp [ExecCost.add]; unfold PHYS_MID_0 at hcyc; omega,
      by simp [ExecCost.add, hblk, PHYS_MID_0], by simp [ExecCost.add, hcal, PHYS_MID_0]⟩
    · split_ifs at hmemFG ⊢; exact hmemFG.1; exact hmemFG.1
    · split_ifs at hmemFG ⊢ <;> (intro a ha; rw [hmemFG.2 a ha, hmem23 a])
  -- Phase 2: Right guard (`e5`) + Merge + Store to `dstBuf[who]`
  rw [ftsMergePairM_if_eq]
  simp only [Nat.mul_zero, Nat.zero_add]
  refine (simRun_bind_cost hRunL (m₂ := 343) (y₂ := 359 + 8 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 8) (k₂ := 8)
    (Q := fun t (res : Node × Option Node) =>
      t.pc = (if who + 1 < wS then 0x1fc8#64 else 0x23dc#64) ∧
      t.getReg .x2 = spM ∧ t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x8 = BitVec.ofNat 64 leafT ∧ t.getReg .x9 = BitVec.ofNat 64 whoT ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = BitVec.ofNat 64 (who + 1) ∧
      t.getReg .x22 = BitVec.ofNat 64 rowS ∧
      RegsPreserved tmClob s t ∧
      (if rowS = 0 then InMerkle res.1 else InChain res.1) ∧
      BufSlotAt t (rowBuf dstUseRcur) who res.1 ∧
      (if who = whoT then ∃ n0, res.2 = some n0 ∧ InChain n0 ∧ NarrSlotAt t (narrBase + 2) n0 else res.2 = none) ∧
      MemEqOutside
        (if who = whoT then
           [(0x1000, 0x1040), (0x1200, 0x1220),
            ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32),
            (0x2000 + 32 * (narrBase + 2), 0x2000 + 32 * (narrBase + 2) + 32),
            (spM.toNat - 48, spM.toNat)]
         else [(0x1000, 0x1040), (0x1200, 0x1220),
               ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32)]) s t)
    fun u3 gL ⟨hu3pc, hu3_2, hu3_4, hu3_8, hu3_9, hu3_18, hu3_19, hu3_22,
        hu3_14, hu3_15, hu3_16, hchL1, hchL2, hregs03, hsaveL, hmem03⟩ => by
      have hu3_fr : ∀ off ≤ 40, u3.getMem (spM + BitVec.ofNat 64 off) = s.getMem (spM + BitVec.ofNat 64 off) := fun off hoff => by
        have ha : (spM + BitVec.ofNat 64 off).toNat = spM.toNat + off := by
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
        exact hmem03 _ (by intro rng hr; split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega))
      have hu3_fr16 : u3.getMem (spM + 16#64) = rowBuf dstUseRcur := (hu3_fr 16 (by decide)).trans hfr16
      have hu3_fr24 : u3.getMem (spM + 24#64) = BitVec.ofNat 64 wS := (hu3_fr 24 (by decide)).trans hfr24
      have hu3_fr32 : u3.getMem (spM + 32#64) = BitVec.ofNat 64 narrBase := (hu3_fr 32 (by decide)).trans hfr32
      have hu3_e5 : EbufSlotAt u3 5 e5 := by
        refine ebufSlotAt_of_frame he5 hmem03 (fun rng hr => ?_) (by decide)
        split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)
      have hsubR : CodeAt signImage 0x230c#64 mdBlkJ0RPre := md_code_sub (lo := 239) (len := 24) (by decide)
      have hoblR : mdSymJ0RPre.res.obligs u3 := by
        have hv32 := bv_spM_off_valid spM 32 hspHi hspAl (by decide) (by decide)
        simp only [Result.obligs, mdSymJ0RPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu3_2,
          hv32, true_and, and_true]
      have hstR0 : Steps signImage u3 24 24 (mdSymJ0RPre.res.st.toState u3 (mdSymJ0RPre.res.pc.eval u3)) :=
        Steps.of_eq (symRun_sound mdSymJ0RPre hsubR u3 hu3pc hoblR) rfl rfl
      set u4 := mdSymJ0RPre.res.st.toState u3 (mdSymJ0RPre.res.pc.eval u3) with hu4
      have hu4pc : u4.pc = 0x236c#64 := by simp only [hu4, SymState.toState_pc, mdSymJ0RPre.res, E.eval]
      have hregs34 : RegsPreserved tmJ1InnerClob u3 u4 := SymState.regsPreserved mdPresJ0RPre u3 _
      have hmem34 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil mdNilJ0RPre u3 _
      have hjalR := md_jal_ra_at (lo := 263) (w := 0xf2cff0ef#32) (off := 0x1ff72c#21) (by decide) rfl rfl u4 hu4pc
      set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ff72c#21) with hu5
      have hu5pc : u5.pc = SG_PC_fts_guard_opt := by
        change u4.pc + signExtend21 0x1ff72c#21 = SG_PC_fts_guard_opt; rw [hu4pc, SG_PC_fts_guard_opt]; decide
      have hu5reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
        rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have hu4_13 : u4.getReg .x13 = BitVec.ofNat 64 (if decide (who = whoT ∧ (leafT / 4) ^^^ 1 = 1) then 1 else 0) := by
        simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval,
          hu3_8, hu3_9, hu3_19, show (2#64 : Word).toNat % 64 = 2 from rfl, hbR]
        rw [← @BitVec.xor_zero 64 (BitVec.ofNat 64 (leafT / 4)),
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl]
        change (if BitVec.ult ((BitVec.ofNat 64 (leafT / 4) ^^^ BitVec.ofNat 64 0) |||
            (BitVec.ofNat 64 who ^^^ BitVec.ofNat 64 whoT)) 1#64 then 1#64 else 0#64) = _
        rw [bv_ult_or_one_eq (by omega) (by decide) (by omega) (by omega)]
        have heq : (leafT / 4 = 0 ∧ who = whoT) ↔ (who = whoT ∧ (leafT / 4) ^^^ 1 = 1) := by
          rw [and_comm, xor1_one_iff hldiv]
        simp only [heq]
      have hfgR := ftsGuardOpt_wire_spec rowS 0 who 1 pos PHYS_MID_0 (cw 0) (narrBase + 2)
        false (decide (who = whoT ∧ (leafT / 4) ^^^ 1 = 1)) e5
        (by omega) (by decide) (by omega) (by decide) (by decide) (by unfold PHYS_MID_0; omega) (by omega)
        spM (by omega) (by omega) hspAl u5 hu5pc
        (by rw [hu5reg .x2 (by decide), hregs34 .x2 (by decide), hu3_2])
        (by rw [hu5reg .x10 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get,
              E.eval, BinOp.eval, hu3_19, hu3_22, show (8#64 : Word).toNat % 64 = 8 from rfl,
              show (16#64 : Word).toNat % 64 = 16 from rfl]
            exact w0MidGuard_j0_1_bv rowS who (by omega) (by omega))
        (by rw [hu5reg .x11 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_4])
        (by rw [hu5reg .x12 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu5reg .x13 (by decide), hu4_13])
        (by rw [hu5reg .x14 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval]; simpa [he5a] using hu3_e5.1)
        (by rw [hu5reg .x15 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval]; simpa [he5a] using hu3_e5.2.1)
        (by rw [hu5reg .x16 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval]; simpa [he5a] using hu3_e5.2.2)
        (by rw [hu5reg .x17 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval]; rfl)
        (by rw [hu5reg .x5 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_18, hx18, hpk]; simpa using hcw0ext)
        (by rw [hu5reg .x6 (by decide)]; simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_2, hu3_fr32, hn2])
      have hRunR : SimRun signImage u3
          (ftsGuardWithSave pos rowS 0 who 1 PHYS_MID_0 false
            (if who = whoT ∧ (leafT / 4) ^^^ 1 = 1 then some (cw 0) else none) e5) 281
          (fun u6 gR c =>
            (u6.pc = 0x2370#64 ∧
             u6.getReg .x24 = nodeLo0 gL.1 ∧ u6.getReg .x25 = nodeLo1 gL.1 ∧
             u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL.1) ∧
             u6.getReg .x14 = nodeLo0 gR.1 ∧ u6.getReg .x15 = nodeLo1 gR.1 ∧
             u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR.1) ∧
             InChain gR.1 ∧ (∀ m, gR.2 = some m → InChain m) ∧
             RegsPreserved tmJ1InnerClob u3 u6 ∧
             (if who = whoT ∧ (leafT / 4) ^^^ 1 = 1 then ∃ mid, gR.2 = some mid ∧ NarrSlotAt u6 (narrBase + 2) mid else gR.2 = none) ∧
             MemEqOutside
               (if who = whoT ∧ (leafT / 4) ^^^ 1 = 1 then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * (narrBase + 2), 0x2000 + 32 * (narrBase + 2) + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]) u3 u6) ∧
            c.steps ≤ 281 ∧ c.cycles ≤ 295 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7) := by
        have hst35 : Steps signImage u3 25 25 u5 := Steps.of_eq (hstR0.trans hjalR) rfl rfl
        have hfgR' := SimRun.steps_then hst35 hfgR
        simp only [decide_eq_true_eq] at hfgR'
        refine hfgR'.conseq (by decide) ?_
        rintro u6 gR c ⟨c', ⟨hu6pc, hu6_14, hu6_15, hu6_16, _, hchR, hregsFG, hmemFG, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
        have hu4_24 : u4.getReg .x24 = nodeLo0 gL.1 := by
          simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_14]
        have hu4_25 : u4.getReg .x25 = nodeLo1 gL.1 := by
          simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_15]
        have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit gL.1) := by
          simp only [hu4, SymState.toState_getReg, mdSymJ0RPre.res, RegFile.get, E.eval, BinOp.eval, hu3_16]
        have hu5p : RegsPreserved [.x1] u4 u5 := fun r hr => hu5reg r (by intro h; subst h; simp at hr)
        have hfgSub : ∀ r, r ∈ ftsGuardOptClob → r ∈ tmJ1InnerClob := by unfold ftsGuardOptClob tmJ1InnerClob tmInnerClob; decide
        have hregs36 : RegsPreserved tmJ1InnerClob u3 u6 :=
          hregs34.trans (hu5p.trans hregsFG (by unfold tmJ1InnerClob tmInnerClob; decide) hfgSub) (fun _ h => h) (fun _ h => h)
        have hu6pc' : u6.pc = 0x2370#64 := by
          rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
        have hchR' := hchR trivial he5Ch
        have hmem35 : ∀ a, u5.getMem a = u3.getMem a := fun a => by
          rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34 a]
        refine ⟨⟨hu6pc',
          (hregsFG .x24 (by decide)).trans ((hu5reg .x24 (by decide)).trans hu4_24),
          (hregsFG .x25 (by decide)).trans ((hu5reg .x25 (by decide)).trans hu4_25),
          (hregsFG .x26 (by decide)).trans ((hu5reg .x26 (by decide)).trans hu4_26),
          hu6_14, hu6_15, hu6_16, hchR'.1, hchR'.2, hregs36, ?_, ?_⟩,
          by simp [ExecCost.add]; unfold PHYS_MID_0 at hst; omega,
          by simp [ExecCost.add]; unfold PHYS_MID_0 at hcyc; omega,
          by simp [ExecCost.add, hblk, PHYS_MID_0], by simp [ExecCost.add, hcal, PHYS_MID_0]⟩
        · split_ifs at hmemFG ⊢; exact hmemFG.1; exact hmemFG.1
        · split_ifs at hmemFG ⊢ <;> (intro a ha; rw [hmemFG.2 a ha, hmem35 a])
      -- Bind Right guard -> Pair merge + StoreLoop
      refine simRun_bind_cost hRunR (m₂ := 62) (y₂ := 64 + ORACLE_QUERY_RISCV_CYCLES) (b₂ := 1) (k₂ := 1)
        fun u6 gR ⟨hu6pc, hu6_24, hu6_25, hu6_26, hu6_14, hu6_15, hu6_16, _, hchR2, hregs36, hsaveR, hmem36⟩ => by
        have hsubP : CodeAt signImage 0x2370#64 mdBlkJ0PairPre := md_code_sub (lo := 264) (len := 12) (by decide)
        have hstP : Steps signImage u6 12 12 (mdSymJ0PairPre.res.st.toState u6 (mdSymJ0PairPre.res.pc.eval u6)) :=
          Steps.of_eq (symRun_sound mdSymJ0PairPre hsubP u6 hu6pc trivial) rfl rfl
        set u7 := mdSymJ0PairPre.res.st.toState u6 (mdSymJ0PairPre.res.pc.eval u6) with hu7
        have hu7pc : u7.pc = 0x23a0#64 := by simp only [hu7, SymState.toState_pc, mdSymJ0PairPre.res, E.eval]
        have hregs67 : RegsPreserved tmInnerClob u6 u7 := SymState.regsPreserved mdPresJ0PairPre u6 _
        have hmem67 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil mdNilJ0PairPre u6 _
        have hu6_2 : u6.getReg .x2 = spM := (hregs36 .x2 (by decide)).trans hu3_2
        have hu6_4 : u6.getReg .x4 = BitVec.ofNat 64 pos := (hregs36 .x4 (by decide)).trans hu3_4
        have hu6_19 : u6.getReg .x19 = BitVec.ofNat 64 who := (hregs36 .x19 (by decide)).trans hu3_19
        have hu6_22 : u6.getReg .x22 = BitVec.ofNat 64 rowS := (hregs36 .x22 (by decide)).trans hu3_22
        have hu6_fr : ∀ off ≤ 40, u6.getMem (spM + BitVec.ofNat 64 off) = s.getMem (spM + BitVec.ofNat 64 off) := fun off hoff => by
          have ha : (spM + BitVec.ofNat 64 off).toNat = spM.toNat + off := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
          rw [hmem36 _ (by intro rng hr; split_ifs at hr <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> omega)), hu3_fr off hoff]
        have hu7_22 : u7.getReg .x22 = BitVec.ofNat 64 rowS := (hregs67 .x22 (by decide)).trans hu6_22
        have hmt0 : SimRun signImage u7 (HashSpec.query (wireFtsNode pos rowS 0 who 0 gL.1 gR.1)) 41
            (fun u8 ans c =>
              let out := if decide (rowS = 0) then merkleNodeOf ans else chainNodeOf ans
              (u8.pc = 0x23b8#64 ∧
               u8.getReg .x14 = nodeLo0 out ∧ u8.getReg .x15 = nodeLo1 out ∧
               u8.getReg .x16 = BitVec.ofNat 64 (nodeHiBit out) ∧
               RegsPreserved tmInnerClob u7 u8 ∧
               MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u7 u8) ∧
              c.steps ≤ 41 ∧ c.cycles ≤ 43 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
          have hmt := mdMergeTail_spec 276 281 (by decide) (by decide)
            0x8d8ff0ef#32 0x1ff0d8#21 rfl rfl (by decide)
            0xfcdfe0ef#32 0x1fefcc#21 rfl rfl (by decide)
            (decide (rowS = 0)) (if rowS = 0 then 4 else 3)
            (w0FtsNode rowS 0 who 0) pos (by unfold w0FtsNode TAG_FTS_NODE; omega) gL.1 gR.1 u7 hu7pc
            (fun ua hua hreg7a => by
              have hsubA : CodeAt signImage 0x23a4#64 mdBlkJ0HoutArgs := md_code_sub (lo := 277) (len := 3) (by decide)
              have hstA : Steps signImage ua 3 3 (mdSymJ0HoutArgs.res.st.toState ua (mdSymJ0HoutArgs.res.pc.eval ua)) :=
                Steps.of_eq (symRun_sound mdSymJ0HoutArgs hsubA ua hua trivial) rfl rfl
              set ub := mdSymJ0HoutArgs.res.st.toState ua (mdSymJ0HoutArgs.res.pc.eval ua) with hub
              have hregA : RegsPreserved tmInnerClob ua ub := SymState.regsPreserved mdPresJ0HoutArgs ua _
              have hmemA : ∀ a, ub.getMem a = ua.getMem a := SymState.memEq_of_nil mdNilJ0HoutArgs ua _
              have hua22 : ua.getReg .x22 = BitVec.ofNat 64 rowS := (hreg7a .x22 (by decide)).trans hu7_22
              by_cases hr0 : rowS = 0
              · subst hr0
                have hubpc : ub.pc = 0x23b0#64 := by
                  simp only [hub, SymState.toState_pc, mdSymJ0HoutArgs.res, E.eval, CmpOp.eval, hua22]; decide
                have hsubB : CodeAt signImage 0x23b0#64 mdBlkJ0HoutS0 := md_code_sub (lo := 280) (len := 1) (by decide)
                have hstB : Steps signImage ub 1 1 (mdSymJ0HoutS0.res.st.toState ub (mdSymJ0HoutS0.res.pc.eval ub)) :=
                  Steps.of_eq (symRun_sound mdSymJ0HoutS0 hsubB ub hubpc trivial) rfl rfl
                set uc := mdSymJ0HoutS0.res.st.toState ub (mdSymJ0HoutS0.res.pc.eval ub) with huc
                refine ⟨uc, Steps.of_eq (hstA.trans hstB) rfl rfl,
                  by simp only [huc, SymState.toState_pc, mdSymJ0HoutS0.res, E.eval],
                  by simp only [huc, SymState.toState_getReg, mdSymJ0HoutS0.res, RegFile.get, E.eval, BinOp.eval]; rfl,
                  by simp only [huc, SymState.toState_getReg, mdSymJ0HoutS0.res, RegFile.get, E.eval, BinOp.eval,
                       hub, mdSymJ0HoutArgs.res],
                  hregA.trans (SymState.regsPreserved mdPresJ0HoutS0 ub _) (fun _ h => h) (fun _ h => h),
                  fun a => (SymState.memEq_of_nil mdNilJ0HoutS0 ub _ a).trans (hmemA a)⟩
              · have hne0 : BitVec.ofNat 64 rowS ≠ 0#64 := by
                  intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hr0 this
                have hubpc : ub.pc = 0x23b4#64 := by
                  simp only [hub, SymState.toState_pc, mdSymJ0HoutArgs.res, E.eval, CmpOp.eval, hua22,
                    bne_iff_ne, ne_eq, hne0, not_false_eq_true, decide_true, ↓reduceIte]
                simp only [hr0, ↓reduceIte, decide_false, Bool.false_eq_true]
                exact ⟨ub, hstA, hubpc,
                  by simp only [hub, SymState.toState_getReg, mdSymJ0HoutArgs.res, RegFile.get, E.eval, BinOp.eval],
                  by simp only [hub, SymState.toState_getReg, mdSymJ0HoutArgs.res, RegFile.get, E.eval, BinOp.eval],
                  hregA, hmemA⟩)
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval,
                  hu6_22, hu6_19, show (8#64 : Word).toNat % 64 = 8 from rfl, show (24#64 : Word).toNat % 64 = 24 from rfl]
                exact w0MidNode_j0_bv rowS who (by omega) (by omega))
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_4])
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_24])
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_25])
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_26])
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_14])
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_15])
            (by simp only [hu7, SymState.toState_getReg, mdSymJ0PairPre.res, RegFile.get, E.eval, BinOp.eval, hu6_16])
          rw [pairQuery_eq_wireFtsNode] at hmt
          exact hmt.conseq (by split_ifs <;> omega) fun u8 ans c ⟨hp, hst, hcyc, hblk, hcal⟩ _ =>
            ⟨hp, by split_ifs at hst <;> omega, by split_ifs at hcyc <;> omega, hblk, hcal⟩
        have hRunM := simRun_steps_then_cost hstP hmt0
        refine simRun_bind_cost hRunM (m₂ := 9) (y₂ := 9) (b₂ := 0) (k₂ := 0)
          fun u8 ans ⟨hu8pc, hu8_14, hu8_15, hu8_16, hregs78, hmem78⟩ => by
          have hregs68 : RegsPreserved tmInnerClob u6 u8 := hregs67.trans hregs78 (fun _ h => h) (fun _ h => h)
          have hu8_2 : u8.getReg .x2 = spM := (hregs68 .x2 (by decide)).trans hu6_2
          have hu8_19 : u8.getReg .x19 = BitVec.ofNat 64 who := (hregs68 .x19 (by decide)).trans hu6_19
          have hu8_fr : ∀ off ≤ 40, u8.getMem (spM + BitVec.ofNat 64 off) = s.getMem (spM + BitVec.ofNat 64 off) := fun off hoff => by
            have ha : (spM + BitVec.ofNat 64 off).toNat = spM.toNat + off := by
              rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
            rw [hmem78 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega), hmem67, hu6_fr off hoff]
          have hu8_fr16 : u8.getMem (spM + 16#64) = rowBuf dstUseRcur := (hu8_fr 16 (by decide)).trans hfr16
          have hu8_fr24 : u8.getMem (spM + 24#64) = BitVec.ofNat 64 wS := (hu8_fr 24 (by decide)).trans hfr24
          have hsubSA : CodeAt signImage 0x23b8#64 mdBlkJ0StoreLoopA := md_code_sub (lo := 282) (len := 7) (by decide)
          have hoblSA : mdSymJ0StoreLoopA.res.obligs u8 := by
            have hv16 := bv_spM_off_valid spM 16 hspHi hspAl (by decide) (by decide)
            have hvD0 := bv_buf_off_valid dstUseRcur who 0 (by omega) (by decide) (by decide)
            have hvD8 := bv_buf_off_valid dstUseRcur who 8 (by omega) (by decide) (by decide)
            have hvD16 := bv_buf_off_valid dstUseRcur who 16 (by omega) (by decide) (by decide)
            simp only [Result.obligs, mdSymJ0StoreLoopA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu8_2, hu8_19, hu8_fr16, show (5#64 : Word).toNat % 64 = 5 from rfl,
              bv_mid_dst_addr dstUseRcur who 0 (by omega) (by decide),
              bv_mid_dst_addr dstUseRcur who 8 (by omega) (by decide),
              bv_mid_dst_addr dstUseRcur who 16 (by omega) (by decide)]
            simp only [hv16, hvD0, hvD8, hvD16, true_and, and_true]
          have hstSA : Steps signImage u8 7 7 (mdSymJ0StoreLoopA.res.st.toState u8 (mdSymJ0StoreLoopA.res.pc.eval u8)) :=
            Steps.of_eq (symRun_sound mdSymJ0StoreLoopA hsubSA u8 hu8pc hoblSA) rfl rfl
          set u9 := mdSymJ0StoreLoopA.res.st.toState u8 (mdSymJ0StoreLoopA.res.pc.eval u8) with hu9
          have hu9pc : u9.pc = 0x23d4#64 := by simp only [hu9, SymState.toState_pc, mdSymJ0StoreLoopA.res, E.eval]
          have hregs89 : RegsPreserved tmClob u8 u9 := SymState.regsPreserved mdPresJ0StoreLoopA u8 _
          have hmem89 : MemEqOutside [((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32)] u8 u9 :=
            SymState.memEqOutside _ _ (by
              intro kv hkv addr had
              have hdisj := had ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32) List.mem_cons_self
              simp only [mdSymJ0StoreLoopA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
              rcases hkv with rfl | rfl | rfl
              · simp only [Addr.eval, E.eval, BinOp.eval, hu8_2, hu8_19, hu8_fr16, show (5#64 : Word).toNat % 64 = 5 from rfl,
                  bv_mid_dst_addr dstUseRcur who 16 (by omega) (by decide)]
                intro heq; have h := congrArg BitVec.toNat heq
                rw [bufAddr_add_toNat dstUseRcur who 16 (by omega) (by decide)] at h; omega
              · simp only [Addr.eval, E.eval, BinOp.eval, hu8_2, hu8_19, hu8_fr16, show (5#64 : Word).toNat % 64 = 5 from rfl,
                  bv_mid_dst_addr dstUseRcur who 8 (by omega) (by decide)]
                intro heq; have h := congrArg BitVec.toNat heq
                rw [bufAddr_add_toNat dstUseRcur who 8 (by omega) (by decide)] at h; omega
              · simp only [Addr.eval, E.eval, BinOp.eval, hu8_2, hu8_19, hu8_fr16, show (5#64 : Word).toNat % 64 = 5 from rfl,
                  bv_mid_dst_addr dstUseRcur who 0 (by omega) (by decide)]
                intro heq; have h := congrArg BitVec.toNat heq
                rw [bufAddr_add_toNat dstUseRcur who 0 (by omega) (by decide)] at h; omega)
          have hu9_2 : u9.getReg .x2 = spM := (hregs89 .x2 (by decide)).trans hu8_2
          have hu9_fr24 : u9.getMem (spM + 24#64) = BitVec.ofNat 64 wS := by
            have h1 : (spM + 24#64).toNat = spM.toNat + 24 := by
              rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
            rw [hmem89 _ (fun r hr => by
              simp at hr; subst hr; right
              have hb := rowBuf_toNat dstUseRcur; cases dstUseRcur <;> simp at hb <;> omega), hu8_fr24]
          have hsubSB : CodeAt signImage 0x23d4#64 mdBlkJ0StoreLoopB := md_code_sub (lo := 289) (len := 2) (by decide)
          have hoblSB : mdSymJ0StoreLoopB.res.obligs u9 := by
            have hv24 := bv_spM_off_valid spM 24 hspHi hspAl (by decide) (by decide)
            simp only [Result.obligs, mdSymJ0StoreLoopB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu9_2, hv24]
          have hstSB : Steps signImage u9 2 2 (mdSymJ0StoreLoopB.res.st.toState u9 (mdSymJ0StoreLoopB.res.pc.eval u9)) :=
            Steps.of_eq (symRun_sound mdSymJ0StoreLoopB hsubSB u9 hu9pc hoblSB) rfl rfl
          have hstS : Steps signImage u8 9 9 (mdSymJ0StoreLoopB.res.st.toState u9 (mdSymJ0StoreLoopB.res.pc.eval u9)) :=
            Steps.of_eq (hstSA.trans hstSB) rfl rfl
          set t := mdSymJ0StoreLoopB.res.st.toState u9 (mdSymJ0StoreLoopB.res.pc.eval u9) with ht
          have hregs9t : RegsPreserved tmClob u9 t := SymState.regsPreserved mdPresJ0StoreLoopB u9 _
          have hmem9t : ∀ a, t.getMem a = u9.getMem a := SymState.memEq_of_nil mdNilJ0StoreLoopB u9 _
          have hregs8t : RegsPreserved tmClob u8 t := hregs89.trans hregs9t (fun _ h => h) (fun _ h => h)
          have hregs0t : RegsPreserved tmClob s t := by
            have h1 : RegsPreserved tmClob s u6 :=
              hregs03.trans hregs36 (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide)
                (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide)
            have h2 : RegsPreserved tmClob u6 u8 :=
              hregs68.mono (by unfold tmClob tmPairClob tmJ1InnerClob tmInnerClob; decide)
            exact (h1.trans h2 (fun _ h => h) (fun _ h => h)).trans hregs8t (fun _ h => h) (fun _ h => h)
          have hmem8t : MemEqOutside [((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32)] u8 t :=
            fun a ha => (hmem9t a).trans (hmem89 a ha)
          have hmem0t : MemEqOutside
              (if who = whoT then
                 [(0x1000, 0x1040), (0x1200, 0x1220),
                  ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32),
                  (0x2000 + 32 * (narrBase + 2), 0x2000 + 32 * (narrBase + 2) + 32),
                  (spM.toNat - 48, spM.toNat)]
               else [(0x1000, 0x1040), (0x1200, 0x1220),
                     ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32)]) s t := by
            intro a ha
            have ha8t : a.toNat < (rowBuf dstUseRcur).toNat + 32 * who ∨ (rowBuf dstUseRcur).toNat + 32 * who + 32 ≤ a.toNat := by
              split_ifs at ha <;> exact ha ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32) (by simp)
            have ha78 : ∀ r ∈ [(0x1000, 0x1040), (0x1200, 0x1220)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr; split_ifs at ha <;> exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
            rw [hmem8t a (by intro r hr; simp at hr; subst hr; exact ha8t), hmem78 a ha78, hmem67 a]
            have ha36 : ∀ r ∈ (if who = whoT ∧ (leafT / 4) ^^^ 1 = 1 then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * (narrBase + 2), 0x2000 + 32 * (narrBase + 2) + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              by_cases hR : who = whoT ∧ (leafT / 4) ^^^ 1 = 1
              · simp only [eq_true hR, ↓reduceIte] at hr; simp only [eq_true hR.1, ↓reduceIte] at ha
                exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
              · simp only [hR, ↓reduceIte] at hr; exact ha78 r hr
            have ha03 : ∀ r ∈ (if who = whoT ∧ (leafT / 4) ^^^ 1 = 0 then
                  [(0x1000, 0x1040), (0x1200, 0x1220),
                   (0x2000 + 32 * (narrBase + 2), 0x2000 + 32 * (narrBase + 2) + 32), (spM.toNat - 48, spM.toNat)]
                else [(0x1000, 0x1040), (0x1200, 0x1220)]), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              by_cases hL : who = whoT ∧ (leafT / 4) ^^^ 1 = 0
              · simp only [eq_true hL, ↓reduceIte] at hr; simp only [eq_true hL.1, ↓reduceIte] at ha
                exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp)
              · simp only [hL, ↓reduceIte] at hr; exact ha78 r hr
            rw [hmem36 a ha36, hmem03 a ha03]
          have hadd1 : BitVec.ofNat 64 who + 1#64 = BitVec.ofNat 64 (who + 1) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          have hu9_19 : u9.getReg .x19 = BitVec.ofNat 64 (who + 1) := by
            simp only [hu9, SymState.toState_getReg, mdSymJ0StoreLoopA.res, RegFile.get, E.eval, BinOp.eval, hu8_19, hadd1]
          have htpc : t.pc = if who + 1 < wS then 0x1fc8#64 else 0x23dc#64 := by
            simp only [ht, SymState.toState_pc, mdSymJ0StoreLoopB.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval,
              hu9_2, hu9_19, hu9_fr24, bv_ult_nat_iff (a := who + 1) (b := wS) (by omega) (by omega)]
            by_cases hlt : who + 1 < wS <;> simp [hlt]
          have ht19 : t.getReg .x19 = BitVec.ofNat 64 (who + 1) := by
            simp only [ht, SymState.toState_getReg, mdSymJ0StoreLoopB.res, RegFile.get, E.eval, hu9_19]
          have hne08 : bufAddr (rowBuf dstUseRcur) who ≠ bufAddr (rowBuf dstUseRcur) who + 8#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [bufAddr_add_toNat dstUseRcur who 8 (by omega) (by decide),
              show (bufAddr (rowBuf dstUseRcur) who).toNat = (rowBuf dstUseRcur).toNat + 32 * who from by
                simpa [BitVec.add_zero] using bufAddr_add_toNat dstUseRcur who 0 (by omega) (by decide)] at this; omega
          have hne016 : bufAddr (rowBuf dstUseRcur) who ≠ bufAddr (rowBuf dstUseRcur) who + 16#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [bufAddr_add_toNat dstUseRcur who 16 (by omega) (by decide),
              show (bufAddr (rowBuf dstUseRcur) who).toNat = (rowBuf dstUseRcur).toNat + 32 * who from by
                simpa [BitVec.add_zero] using bufAddr_add_toNat dstUseRcur who 0 (by omega) (by decide)] at this; omega
          have hne816 : bufAddr (rowBuf dstUseRcur) who + 8#64 ≠ bufAddr (rowBuf dstUseRcur) who + 16#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [bufAddr_add_toNat dstUseRcur who 8 (by omega) (by decide),
                bufAddr_add_toNat dstUseRcur who 16 (by omega) (by decide)] at this; omega
          set outNode := if decide (rowS = 0) then merkleNodeOf ans else chainNodeOf ans
          have htdst : BufSlotAt t (rowBuf dstUseRcur) who outNode := by
            refine ⟨?_, ?_, ?_⟩
            · rw [hmem9t]; simp only [hu9, SymState.toState_getMem, mdSymJ0StoreLoopA.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_2, hu8_19, hu8_fr16, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_mid_dst_addr dstUseRcur who 0 (by omega) (by decide),
                bv_mid_dst_addr dstUseRcur who 8 (by omega) (by decide),
                bv_mid_dst_addr dstUseRcur who 16 (by omega) (by decide), BitVec.add_zero,
                hne08, hne016, ite_false, ite_true]; exact hu8_14
            · rw [hmem9t]; simp only [hu9, SymState.toState_getMem, mdSymJ0StoreLoopA.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_2, hu8_19, hu8_fr16, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_mid_dst_addr dstUseRcur who 0 (by omega) (by decide),
                bv_mid_dst_addr dstUseRcur who 8 (by omega) (by decide),
                bv_mid_dst_addr dstUseRcur who 16 (by omega) (by decide), BitVec.add_zero,
                hne816, ite_false, ite_true]; exact hu8_15
            · rw [hmem9t]; simp only [hu9, SymState.toState_getMem, mdSymJ0StoreLoopA.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hu8_2, hu8_19, hu8_fr16, show (5#64 : Word).toNat % 64 = 5 from rfl,
                bv_mid_dst_addr dstUseRcur who 0 (by omega) (by decide),
                bv_mid_dst_addr dstUseRcur who 8 (by omega) (by decide),
                bv_mid_dst_addr dstUseRcur who 16 (by omega) (by decide), BitVec.add_zero,
                ite_true]; exact hu8_16
          have hdom : if rowS = 0 then InMerkle outNode else InChain outNode := by
            by_cases hr0 : rowS = 0
            · simp only [outNode, hr0, ↓reduceIte, decide_true]; exact inMerkle_merkleNodeOf ans
            · simp only [outNode, hr0, ↓reduceIte, decide_false, Bool.false_eq_true]; exact inChain_chainNodeOf ans
          have hmem6t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
              ((rowBuf dstUseRcur).toNat + 32 * who, (rowBuf dstUseRcur).toNat + 32 * who + 32)] u6 t :=
            fun a ha => by
              rw [hmem8t a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
                  hmem78 a (fun r hr => ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)),
                  hmem67 a]
          have hsaveOR : if who = whoT then ∃ n0, gL.2.or gR.2 = some n0 ∧ InChain n0 ∧ NarrSlotAt t (narrBase + 2) n0
            else gL.2.or gR.2 = none := by
            by_cases hw : who = whoT
            · by_cases hbit : (leafT / 4) ^^^ 1 = 0
              · have hL : who = whoT ∧ (leafT / 4) ^^^ 1 = 0 := ⟨hw, hbit⟩
                have hR : ¬(who = whoT ∧ (leafT / 4) ^^^ 1 = 1) := by omega
                simp only [eq_true hL, eq_false hR, ↓reduceIte] at hsaveL hsaveR hmem36; simp only [eq_true hw, ↓reduceIte]
                obtain ⟨mid, hmid, hns3⟩ := hsaveL
                have hns6 : NarrSlotAt u6 (narrBase + 2) mid := narrSlotAt_of_frame hns3 hmem36
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega) (by omega)
                have hnst : NarrSlotAt t (narrBase + 2) mid := narrSlotAt_of_frame hns6 hmem6t
                  (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl; right; omega; right; omega
                    left; rw [rowBuf_toNat]; cases dstUseRcur <;> simp <;> omega) (by omega)
                exact ⟨mid, by simp [hmid, Option.or], hchL2 mid hmid, hnst⟩
              · have hbit1 : (leafT / 4) ^^^ 1 = 1 := by omega
                have hL : ¬(who = whoT ∧ (leafT / 4) ^^^ 1 = 0) := by omega
                have hR : who = whoT ∧ (leafT / 4) ^^^ 1 = 1 := ⟨hw, hbit1⟩
                simp only [eq_false hL, eq_true hR, ↓reduceIte] at hsaveL hsaveR; simp only [eq_true hw, ↓reduceIte]
                obtain ⟨mid, hmid, hns6⟩ := hsaveR
                have hnst : NarrSlotAt t (narrBase + 2) mid := narrSlotAt_of_frame hns6 hmem6t
                  (fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl; right; omega; right; omega
                    left; rw [rowBuf_toNat]; cases dstUseRcur <;> simp <;> omega) (by omega)
                exact ⟨mid, by simp [hsaveL, hmid, Option.or], hchR2 mid hmid, hnst⟩
            · have hL : ¬(who = whoT ∧ (leafT / 4) ^^^ 1 = 0) := fun h => hw h.1
              have hR : ¬(who = whoT ∧ (leafT / 4) ^^^ 1 = 1) := fun h => hw h.1
              simp only [eq_false hL, eq_false hR, ↓reduceIte] at hsaveL hsaveR; simp only [eq_false hw, ↓reduceIte]
              simp [hsaveL, hsaveR, Option.or]
          exact simRun_of_steps_val_post (outNode, gL.2.or gR.2) hstS
            ⟨htpc, (hregs0t .x2 (by decide)).trans hsp, (hregs0t .x4 (by decide)).trans hx4,
             (hregs0t .x8 (by decide)).trans hx8, (hregs0t .x9 (by decide)).trans hx9,
             hregs0t .x18 (by decide), ht19,
             (hregs0t .x22 (by decide)).trans hx22, hregs0t, hdom, htdst, hsaveOR, hmem0t⟩)


end ShrincsGolfCandidate.Cubic3S.Machine.FtsSignMid
