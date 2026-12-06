import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Machine.FtsSignTerm
import ShrincsGolfCandidate.Cubic3S.Machine.FtsSignMid

/-!
# `Cubic3S` Sign `fts_sign_all` End-to-End Machine Refinement (`FtsSign.lean`)

Composes:
1. Prologue (`0x1afc#64..0x1b7c#64`, `32` insns): save callee-saved frame `[sp-96, sp)`,
   unpack `pos`, `path53`, `x15`, `who15`, `decodeTermCw termRank`.
2. Terminal row (`FtsSignTerm.ftsTermRow_spec`, `0x1b7c#64..0x1f50#64`, `48,640` blocks).
3. 16 middle rows (`FtsSignMid.ftsMidRows_spec`, `0x1f50#64..0x2408#64`, `760,200` blocks).
4. Upper `u = 3` Merkle tree + Epilogue (`0x2408#64..0x253c#64`, `77` insns, `6` blocks).

Exports `DigFtsAt`, `FtsRanksAt`, `ftsSignClob`, `ftsSignMemRanges`, `FTS_SIGN_MAX_STEPS`,
`ftsSignLocal`, `ftsSignLocal_eq_ftsSignM`, and `ftsSignAll_spec` (`808,846` blocks, `≤ 155M` cycles).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.FtsSign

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
open ShrincsGolfCandidate.Cubic3S.Machine.FtsSignMid

/-! ============================================================================
    SECTION 1: Public Interface Predicates & `OracleComp` Bridge
    ============================================================================ -/

def FTS_SIGN_MAX_STEPS : Nat := 40000000

def DigFtsAt (s : MachineState) (pos path53 : Nat) : Prop :=
  pos < 2 ^ 37 ∧ path53 < 2 ^ 53 ∧
  s.getMem ADDR_DIG >>> 27 = BitVec.ofNat 64 pos ∧
  (s.getMem (ADDR_DIG + 8#64) <<< 11) >>> 11 = BitVec.ofNat 64 path53

theorem DigFtsAt.of_words (s : MachineState) (w0 w1 : BitVec 64)
    (hw0 : s.getMem ADDR_DIG = w0) (hw1 : s.getMem (ADDR_DIG + 8#64) = w1) :
    DigFtsAt s (w0.toNat / 2 ^ 27) (w1.toNat % 2 ^ 53) := by
  refine ⟨by have := w0.isLt; omega, Nat.mod_lt _ (by decide), ?_, ?_⟩
  · rw [hw0]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := w0.isLt; omega)]
  · rw [hw1]; apply BitVec.eq_of_toNat_eq
    have hmod : w1.toNat % 2 ^ 53 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod, Nat.shiftRight_eq_div_pow]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 53 * 2 ^ 11 := by decide
    have hm : (w1.toNat * 2 ^ 11) % 2 ^ 64 = (w1.toNat % 2 ^ 53) * 2 ^ 11 := by
      rw [h64, Nat.mul_mod_mul_right]
    rw [hm, Nat.mul_div_cancel _ (by decide)]

def FtsRanksAt (s : MachineState) (midRanks : Fin R_MID → Fin N_MID) (termRank : Fin N_TERM) : Prop :=
  (∀ r : Fin R_MID, s.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val) ∧
  s.getByte (ADDR_RANKS + 16#64) = BitVec.ofNat 8 termRank.val

def ftsSignClob : List Reg :=
  [.x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def ftsSignMemRanges (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x1400, 0x1600),
   (0x1800, 0x1820), (0x2080, 0x26E0), (0x3120, 0x3180), (0x8000, 0x10000),
   (sp.toNat - 208, sp.toNat)]

def ftsSignLocal (skSeed : BitVec 128) (pos path53 : Nat)
    (midRanks : Fin R_MID → Fin N_MID) (termRank : Fin N_TERM) :
    OracleComp HashSpec ((Node × Node) × Node × List Node × List Node) := do
  let x15 := path53 % 4
  let who15 := (path53 / 4) % W_FULL
  let cwT := decodeTermCw termRank
  let (rnext, (nTermL, nTerm1, nTerm0)) ← FtsSignTerm.ftsTermRowM skSeed pos who15 x15 cwT
  let (top8, midNodes) ← FtsSignMid.ftsMidRowsLocalGo pos path53 midRanks R_MID rnext []
  let u0 := path53 / 2 ^ 50
  let (children, upperAuth) ← Scheme.ftsUpperSignM pos u0 top8
  pure (children, nTermL, [nTerm1, nTerm0] ++ midNodes, upperAuth)

private theorem ftsGuardChainM_eq_scheme (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ start steps nd,
      FtsSignTerm.ftsGuardChainM pos s j who idx isTermLeaf start steps nd =
      Scheme.ftsGuardChainM pos s j who idx isTermLeaf start steps nd := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; rfl
  | succ steps ih =>
    intro nd
    simp only [FtsSignTerm.ftsGuardChainM, Scheme.ftsGuardChainM, Lib.FiniteTable.hQuery, FtsSignTerm.ftsGuardRed, Scheme.ftsGuardRed]
    congr 1; funext ans; exact ih (start + 1) _

private theorem ftsGuardWithSave_eq_scheme (pos s j who idx cap : Nat) (isTermLeaf : Bool)
    (saveD : Option Nat) (nd : Node) :
    FtsSignTerm.ftsGuardWithSave pos s j who idx cap isTermLeaf saveD nd =
    Scheme.ftsGuardWithSave pos s j who idx cap isTermLeaf saveD nd := by
  cases saveD with
  | none =>
    simp only [FtsSignTerm.ftsGuardWithSave, Scheme.ftsGuardWithSave, ftsGuardChainM_eq_scheme]
  | some d =>
    simp only [FtsSignTerm.ftsGuardWithSave, Scheme.ftsGuardWithSave, ftsGuardChainM_eq_scheme]

private theorem ftsMergePairM_eq_scheme (pos s j who pidx cap : Nat) (isRow0Root : Bool)
    (saveSib : Option (Nat × Nat)) (left right : Node) :
    FtsSignTerm.ftsMergePairM pos s j who pidx cap isRow0Root saveSib left right =
    Scheme.ftsMergePairM pos s j who pidx cap isRow0Root saveSib left right := by
  cases saveSib <;>
    simp only [FtsSignTerm.ftsMergePairM, Scheme.ftsMergePairM, Lib.FiniteTable.hQuery, ftsGuardWithSave_eq_scheme]

private theorem ftsTermRowM_eq_scheme (skSeed : BitVec 128) (pos who15 x15 : Nat) (cw : Cw3) :
    FtsSignTerm.ftsTermRowM skSeed pos who15 x15 cw = Scheme.ftsTermRowM skSeed pos who15 x15 cw := by
  have hown : ∀ who tl, FtsSignTerm.ftsTermOwnerM skSeed pos who tl cw = Scheme.ftsTermOwnerM skSeed pos who tl cw := by
    intro who tl
    simp only [FtsSignTerm.ftsTermOwnerM, Scheme.ftsTermOwnerM, Lib.FiniteTable.hQuery,
      ftsGuardWithSave_eq_scheme, ftsMergePairM_eq_scheme]
    repeat' (first | rfl | (congr 1; funext _))
  have hgo : ∀ rem acc saved,
      FtsSignTerm.ftsTermRowGo skSeed pos who15 x15 cw rem acc saved =
      Scheme.ftsTermRowGo skSeed pos who15 x15 cw rem acc saved := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro acc saved
      simp only [FtsSignTerm.ftsTermRowGo, Scheme.ftsTermRowGo, hown]
      congr 1; funext x; exact ih _ _
  exact hgo W_FULL [] (0, 0, 0)

private theorem ftsMidRowsLocalGo_eq_scheme (gd : HMsgOut) :
    ∀ rem src saved,
      FtsSignMid.ftsMidRowsLocalGo gd.pos.val gd.path53.toNat gd.midRanks rem src saved =
      Scheme.ftsMidRowsGo gd rem src saved := by
  have hown : ∀ s who src tl cw,
      FtsSignMid.ftsMidOwnerM gd.pos.val s who src tl cw =
      Scheme.ftsMidOwnerM gd.pos.val s who src tl cw := by
    intro s who src tl cw
    simp only [FtsSignMid.ftsMidOwnerM, Scheme.ftsMidOwnerM, ftsMergePairM_eq_scheme]
    repeat' (first | rfl | (congr 1; funext _))
  have hrow : ∀ s wS whoT leafT src cw rem acc saved,
      FtsSignMid.ftsMidRowGo gd.pos.val s wS whoT leafT src cw rem acc saved =
      Scheme.ftsMidRowGo gd.pos.val s wS whoT leafT src cw rem acc saved := by
    intro s wS whoT leafT src cw rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro acc saved
      simp only [FtsSignMid.ftsMidRowGo, Scheme.ftsMidRowGo, hown]
      congr 1; funext x; exact ih _ _
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro src saved
    simp only [FtsSignMid.ftsMidRowsLocalGo, Scheme.ftsMidRowsGo, FtsSignMid.ftsMidStep, Scheme.ftsMidStep,
      FtsSignMid.ftsMidRowM, Scheme.ftsMidRowM, hrow]
    congr 1; funext x; exact ih _ _

theorem ftsSignLocal_eq_ftsSignM (skSeed : BitVec 128) (gd : HMsgOut) :
    ftsSignLocal skSeed gd.pos.val gd.path53.toNat gd.midRanks gd.termRank =
    Scheme.ftsSignM skSeed gd := by
  simp only [ftsSignLocal, Scheme.ftsSignM, ftsTermRowM_eq_scheme, ftsMidRowsLocalGo_eq_scheme]

/-! ============================================================================
    SECTION 2: Literal Word Lists & Symbolic Blocks (`Prologue` + `Upper/Epilogue`)
    ============================================================================ -/

def ftsSignProWords : List (BitVec 32) := [
  0xfa010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x000012b7#32, 0x24028293#32, 0x0002b203#32,
  0x01b25213#32, 0x0082bb83#32, 0x00bb9b93#32, 0x00bbdb93#32, 0x003bf413#32, 0x002bdb93#32, 0x1ffbf493#32, 0x000012b7#32,
  0x28028293#32, 0x0102c283#32, 0x00229293#32, 0x01000337#32, 0xe1030313#32, 0x006282b3#32, 0x0002e903#32, 0x00000993#32
]

def ftsSignUpWords : List (BitVec 32) := [
  0x00000413#32, 0x000084b7#32, 0x00400913#32, 0x008bd2b3#32, 0x0012c293#32, 0x00529293#32, 0x009282b3#32, 0x0002b703#32,
  0x0082b783#32, 0x0102b803#32, 0x08940513#32, 0x8b0ff0ef#32, 0x00000993#32, 0x00699293#32, 0x009282b3#32, 0x0002b703#32,
  0x0082b783#32, 0x0102b803#32, 0x0202be03#32, 0x0282be83#32, 0x0302bf03#32, 0x00001537#32, 0x10450513#32, 0x00d41293#32,
  0x00556533#32, 0x02499293#32, 0x00556533#32, 0x00020593#32, 0x800ff0ef#32, 0x07800513#32, 0x08600593#32, 0xefdfe0ef#32,
  0x00599293#32, 0x0000c337#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32, 0x00198993#32, 0xf929ece3#32,
  0x0000c4b7#32, 0x00195913#32, 0x00140413#32, 0x00200293#32, 0xf4546ee3#32, 0x008bd2b3#32, 0x0012c293#32, 0x00529293#32,
  0x009282b3#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x08940513#32, 0x808ff0ef#32, 0x0000c2b7#32, 0x0002b703#32,
  0x0082b783#32, 0x0102b803#32, 0x0202be03#32, 0x0282be83#32, 0x0302bf03#32, 0x00000513#32, 0x804ff0ef#32, 0x00013083#32,
  0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32,
  0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06010113#32, 0x00008067#32
]

section
set_option maxRecDepth 200000

private theorem ftsSignProWords_eq : ftsSignProWords = (SG_CODE_fts_sign_all.drop 0).take 32 := rfl
private theorem ftsSignUpWords_eq  : ftsSignUpWords  = (SG_CODE_fts_sign_all.drop 579).take 77 := rfl
private theorem ftsSignProWords_len : ftsSignProWords.length = 32 := rfl
private theorem ftsSignUpWords_len  : ftsSignUpWords.length = 77 := rfl
private theorem sgCodeLenF : SG_CODE_fts_sign_all.length = 656 := rfl

private theorem codeAt_ftsSignPro : CodeAt signImage 0x1afc#64 ftsSignProWords := by
  have h := CodeAt.sub codeAt_SG_fts_sign_all 0 32 (by rw [sgCodeLenF]; omega)
  have hpc : SG_PC_fts_sign_all + BitVec.ofNat 64 (4 * 0) = 0x1afc#64 := rfl
  rwa [hpc, ← ftsSignProWords_eq] at h

private theorem codeAt_ftsSignUp : CodeAt signImage 0x2408#64 ftsSignUpWords := by
  have h := CodeAt.sub codeAt_SG_fts_sign_all 579 77 (by rw [sgCodeLenF])
  have hpc : SG_PC_fts_sign_all + BitVec.ofNat 64 (4 * 579) = 0x2408#64 := rfl
  rwa [hpc, ← ftsSignUpWords_eq] at h

end

private theorem pro_code_sub {lo len : Nat} (hle : lo + len ≤ 32) :
    CodeAt signImage (BitVec.ofNat 64 (0x1afc + 4 * lo)) ((ftsSignProWords.drop lo).take len) := by
  have h := CodeAt.sub codeAt_ftsSignPro lo len (by rw [ftsSignProWords_len]; omega)
  have hpc : (0x1afc#64 : Word) + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x1afc + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (0x1afc#64 : Word).toNat = 0x1afc from rfl,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  simpa [hpc] using h

private theorem up_code_sub {lo len : Nat} (hle : lo + len ≤ 77) :
    CodeAt signImage (BitVec.ofNat 64 (0x2408 + 4 * lo)) ((ftsSignUpWords.drop lo).take len) := by
  have h := CodeAt.sub codeAt_ftsSignUp lo len (by rw [ftsSignUpWords_len]; omega)
  have hpc : (0x2408#64 : Word) + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x2408 + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (0x2408#64 : Word).toNat = 0x2408 from rfl,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  simpa [hpc] using h

private theorem up_jal_ra_at {lo : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : lo + 1 ≤ 77) (hw : (ftsSignUpWords.drop lo).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x2408 + 4 * lo)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := up_code_sub (lo := lo) (len := 1) hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

private def fsBlkPro1a      : List (BitVec 32) := (ftsSignProWords.drop 0).take 13
private def fsBlkPro1b      : List (BitVec 32) := (ftsSignProWords.drop 13).take 13
private def fsBlkPro2a      : List (BitVec 32) := (ftsSignProWords.drop 26).take 4
private def fsBlkPro2b      : List (BitVec 32) := (ftsSignProWords.drop 31).take 1
private def fsBlkUpInit     : List (BitVec 32) := (ftsSignUpWords.drop 0).take 3
private def fsBlkUpAuthPre  : List (BitVec 32) := (ftsSignUpWords.drop 3).take 8
private def fsBlkUpPairInit : List (BitVec 32) := (ftsSignUpWords.drop 12).take 1
private def fsBlkUpPairPre  : List (BitVec 32) := (ftsSignUpWords.drop 13).take 15
private def fsBlkUpHoutArgs : List (BitVec 32) := (ftsSignUpWords.drop 29).take 2
private def fsBlkUpPairNext : List (BitVec 32) := (ftsSignUpWords.drop 32).take 8
private def fsBlkUpLvlNext  : List (BitVec 32) := (ftsSignUpWords.drop 40).take 5
private def fsBlkUpAuth2Pre : List (BitVec 32) := (ftsSignUpWords.drop 45).take 8
private def fsBlkUpChildPre : List (BitVec 32) := (ftsSignUpWords.drop 54).take 8
private def fsBlkEpi        : List (BitVec 32) := (ftsSignUpWords.drop 63).take 14

set_option maxRecDepth 100000 in shrincs_block fsSymPro1a      := symRun {} fsBlkPro1a      0x1afc#64 16
set_option maxRecDepth 100000 in shrincs_block fsSymPro1b      := symRun {} fsBlkPro1b      0x1b30#64 16
set_option maxRecDepth 100000 in shrincs_block fsSymPro2a      := symRun {} fsBlkPro2a      0x1b64#64 6
set_option maxRecDepth 100000 in shrincs_block fsSymPro2b      := symRun {} fsBlkPro2b      0x1b78#64 2
set_option maxRecDepth 100000 in shrincs_block fsSymUpInit     := symRun {} fsBlkUpInit     0x2408#64 4
set_option maxRecDepth 100000 in shrincs_block fsSymUpAuthPre  := symRun {} fsBlkUpAuthPre  0x2414#64 10
set_option maxRecDepth 100000 in shrincs_block fsSymUpPairInit := symRun {} fsBlkUpPairInit 0x2438#64 2
set_option maxRecDepth 100000 in shrincs_block fsSymUpPairPre  := symRun {} fsBlkUpPairPre  0x243c#64 18
set_option maxRecDepth 100000 in shrincs_block fsSymUpHoutArgs := symRun {} fsBlkUpHoutArgs 0x247c#64 4
set_option maxRecDepth 100000 in shrincs_block fsSymUpPairNext := symRun {} fsBlkUpPairNext 0x2488#64 10
set_option maxRecDepth 100000 in shrincs_block fsSymUpLvlNext  := symRun {} fsBlkUpLvlNext  0x24a8#64 8
set_option maxRecDepth 100000 in shrincs_block fsSymUpAuth2Pre := symRun {} fsBlkUpAuth2Pre 0x24bc#64 10
set_option maxRecDepth 100000 in shrincs_block fsSymUpChildPre := symRun {} fsBlkUpChildPre 0x24e0#64 10
set_option maxRecDepth 100000 in shrincs_block fsSymEpi        := symRun {} fsBlkEpi        0x2504#64 16

private def fsUpClob : List Reg := [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x28, .x29, .x30, .x31]
private def fsSavedRegs : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26]

private theorem fsPresPro1a      : regFilePreserved ([.x2]) fsSymPro1a.res.st.regs = true := rfl
private theorem fsPresPro1b      : regFilePreserved ([.x4, .x5, .x8, .x9, .x23]) fsSymPro1b.res.st.regs = true := rfl
private theorem fsPresPro2a      : regFilePreserved ([.x5, .x6]) fsSymPro2a.res.st.regs = true := rfl
private theorem fsPresPro2b      : regFilePreserved ([.x19]) fsSymPro2b.res.st.regs = true := rfl
private theorem fsPresUpInit     : regFilePreserved fsUpClob fsSymUpInit.res.st.regs = true := rfl
private theorem fsPresUpAuthPre  : regFilePreserved tmInnerClob fsSymUpAuthPre.res.st.regs = true := rfl
private theorem fsPresUpPairInit : regFilePreserved [.x19] fsSymUpPairInit.res.st.regs = true := rfl
private theorem fsPresUpPairPre  : regFilePreserved tmInnerClob fsSymUpPairPre.res.st.regs = true := rfl
private theorem fsPresUpHoutArgs : regFilePreserved tmInnerClob fsSymUpHoutArgs.res.st.regs = true := rfl
private theorem fsPresUpPairNext : regFilePreserved [.x5, .x6, .x19] fsSymUpPairNext.res.st.regs = true := rfl
private theorem fsPresUpLvlNext  : regFilePreserved [.x5, .x8, .x9, .x18] fsSymUpLvlNext.res.st.regs = true := rfl
private theorem fsPresUpAuth2Pre : regFilePreserved tmInnerClob fsSymUpAuth2Pre.res.st.regs = true := rfl
private theorem fsPresUpChildPre : regFilePreserved tmInnerClob fsSymUpChildPre.res.st.regs = true := rfl
private theorem fsPresEpi        : regFilePreserved (.x2 :: fsSavedRegs) fsSymEpi.res.st.regs = true := rfl

private theorem fsNilPro1b      : fsSymPro1b.res.st.mem = [] := rfl
private theorem fsNilPro2a      : fsSymPro2a.res.st.mem = [] := rfl
private theorem fsNilPro2b      : fsSymPro2b.res.st.mem = [] := rfl
private theorem fsNilUpInit     : fsSymUpInit.res.st.mem = [] := rfl
private theorem fsNilUpAuthPre  : fsSymUpAuthPre.res.st.mem = [] := rfl
private theorem fsNilUpPairInit : fsSymUpPairInit.res.st.mem = [] := rfl
private theorem fsNilUpPairPre  : fsSymUpPairPre.res.st.mem = [] := rfl
private theorem fsNilUpHoutArgs : fsSymUpHoutArgs.res.st.mem = [] := rfl
private theorem fsNilUpLvlNext  : fsSymUpLvlNext.res.st.mem = [] := rfl
private theorem fsNilUpAuth2Pre : fsSymUpAuth2Pre.res.st.mem = [] := rfl
private theorem fsNilUpChildPre : fsSymUpChildPre.res.st.mem = [] := rfl
private theorem fsNilEpi        : fsSymEpi.res.st.mem = [] := rfl

/-! ============================================================================
    SECTION 3: Upper Merkle (`0x2408#64..0x2504#64`) Helper & Full Proof
    ============================================================================ -/

private theorem bv_rnext_off (idx off : Nat) (hidx : idx < 8) (hoff : off ≤ 16) :
    (BitVec.ofNat 64 idx <<< 5) + BitVec.ofNat 64 (0xC000 + off) =
    bufAddr (rowBuf false) idx + BitVec.ofNat 64 off := by
  unfold bufAddr rowBuf
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, show ADDR_RNEXT.toNat = 0xC000 from rfl]
  omega

private theorem bv_up_pair_addr (b : Bool) (pidx off : Nat) (hp : pidx < 4) (hoff : off ≤ 48) :
    ((BitVec.ofNat 64 pidx <<< 6) + rowBuf b) + BitVec.ofNat 64 off =
    (if off < 32 then bufAddr (rowBuf b) (2 * pidx) + BitVec.ofNat 64 off
     else bufAddr (rowBuf b) (2 * pidx + 1) + BitVec.ofNat 64 (off - 32)) := by
  have hb := rowBuf_toNat b
  apply BitVec.eq_of_toNat_eq
  split_ifs with hlt
  · unfold bufAddr
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rw [hb] <;> omega
  · unfold bufAddr
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hb <;> rw [hb] <;> omega

private theorem w0UpperNode_bv (lvl pidx : Nat) (hlvl : lvl < 2) (hpidx : pidx < 4) :
    ((0x1104#64 ||| (BitVec.ofNat 64 lvl <<< 13)) ||| (BitVec.ofNat 64 pidx <<< 36)) =
    BitVec.ofNat 64 (w0FtsNode S_UPPER lvl 0 pidx) := by
  have hbase : (0x1104#64 : Word) = BitVec.ofNat 64 TAG_FTS_NODE ||| (BitVec.ofNat 64 S_UPPER <<< 8) := by decide
  have h0 : ∀ x : Word, x ||| (BitVec.ofNat 64 0 <<< 24) = x := fun x => by simp
  rw [hbase, ← h0 ((BitVec.ofNat 64 TAG_FTS_NODE ||| (BitVec.ofNat 64 S_UPPER <<< 8)) ||| (BitVec.ofNat 64 lvl <<< 13))]
  exact w0FtsNode_bv S_UPPER lvl 0 pidx (by unfold S_UPPER; decide) (by omega) (by decide) hpidx

private theorem pairQuery_eq_wireUpper (pos lvl pidx : Nat) (gl gr : Node) :
    pairQuery (w0FtsNode S_UPPER lvl 0 pidx) pos gl gr = wireFtsNode pos S_UPPER lvl 0 pidx gl gr := by
  unfold pairQuery wireFtsNode w0FtsNode
  apply mkQuery_congr; intro k _
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | hk <;> rfl

/-- One iteration of `SG_PC_fs_u_pair` (`0x243c#64` -> `0x243c#64` if `pidx + 1 < nPairs` else `0x24a8#64`). -/
private theorem fsUpPair_spec
    (pos lvl pidx nPairs : Nat) (curUseRcur : Bool) (lt rt : Node)
    (hpos : pos < 2 ^ 37) (hlvl : lvl < 2) (hpidx : pidx < nPairs) (hnPairs : nPairs ≤ 4)
    (s : MachineState) (hpc : s.pc = 0x243c#64)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 lvl)
    (hx9 : s.getReg .x9 = rowBuf curUseRcur)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 nPairs)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 pidx)
    (hlt : BufSlotAt s (rowBuf curUseRcur) (2 * pidx) lt)
    (hrt : BufSlotAt s (rowBuf curUseRcur) (2 * pidx + 1) rt) :
    SimRun signImage s (Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER lvl 0 pidx lt rt)) 62
      (fun t ans c =>
        let out := merkleNodeOf ans
        (t.pc = (if pidx + 1 < nPairs then 0x243c#64 else 0x24a8#64) ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 lvl ∧
         t.getReg .x9 = rowBuf curUseRcur ∧ t.getReg .x18 = BitVec.ofNat 64 nPairs ∧
         t.getReg .x19 = BitVec.ofNat 64 (pidx + 1) ∧
         RegsPreserved (.x19 :: tmInnerClob) s t ∧
         BufSlotAt t (rowBuf false) pidx out ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220),
           (0xC000 + 32 * pidx, 0xC000 + 32 * pidx + 32)] s t) ∧
        c.steps ≤ 62 ∧ c.cycles ≤ 64 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
  have hsubP : CodeAt signImage 0x243c#64 fsBlkUpPairPre := up_code_sub (lo := 13) (len := 15) (by decide)
  have hoblP : fsSymUpPairPre.res.obligs s := by
    have hval : ∀ off ≤ 48, off % 8 = 0 → accessValid (((BitVec.ofNat 64 pidx <<< 6) + rowBuf curUseRcur) + BitVec.ofNat 64 off) 8 = true := by
      intro off hoff hoal
      rw [bv_up_pair_addr curUseRcur pidx off (by omega) hoff]
      split_ifs with hlt'
      · refine accessValid_of_nat _ 8 ?_ ?_
        · rw [bufAddr_add_toNat curUseRcur (2 * pidx) off (by omega) (by omega), rowBuf_toNat]; cases curUseRcur <;> simp <;> unfold MEMORY_BYTES <;> omega
        · rw [bufAddr_add_toNat curUseRcur (2 * pidx) off (by omega) (by omega), rowBuf_toNat]; cases curUseRcur <;> simp <;> omega
      · refine accessValid_of_nat _ 8 ?_ ?_
        · rw [bufAddr_add_toNat curUseRcur (2 * pidx + 1) (off - 32) (by omega) (by omega), rowBuf_toNat]; cases curUseRcur <;> simp <;> unfold MEMORY_BYTES <;> omega
        · rw [bufAddr_add_toNat curUseRcur (2 * pidx + 1) (off - 32) (by omega) (by omega), rowBuf_toNat]; cases curUseRcur <;> simp <;> omega
    have hv0  := hval 0  (by decide) (by decide)
    have hv8  := hval 8  (by decide) (by decide)
    have hv16 := hval 16 (by decide) (by decide)
    have hv32 := hval 32 (by decide) (by decide)
    have hv40 := hval 40 (by decide) (by decide)
    have hv48 := hval 48 (by decide) (by decide)
    simp only [Result.obligs, fsSymUpPairPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx9, hx19, show (6#64 : Word).toNat % 64 = 6 from rfl, BitVec.add_zero]
    simp only [show accessValid ((BitVec.ofNat 64 pidx <<< 6) + rowBuf curUseRcur) 8 = true from by simpa [BitVec.add_zero] using hv0,
      hv8, hv16, hv32, hv40, hv48, true_and, and_true]
  have hstP : Steps signImage s 15 15 (fsSymUpPairPre.res.st.toState s (fsSymUpPairPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound fsSymUpPairPre hsubP s hpc hoblP) rfl rfl
  set u1 := fsSymUpPairPre.res.st.toState s (fsSymUpPairPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x2478#64 := by simp only [hu1, SymState.toState_pc, fsSymUpPairPre.res, E.eval]
  have hreg01 : RegsPreserved tmInnerClob s u1 := SymState.regsPreserved fsPresUpPairPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil fsNilUpPairPre s _
  have hjal1 := up_jal_ra_at (lo := 28) (w := 0x800ff0ef#32) (off := 0x1ff000#21) (by decide) rfl rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ff000#21) with hu2
  have hu2pc : u2.pc = SG_PC_hash_pair := by
    change u1.pc + signExtend21 0x1ff000#21 = SG_PC_hash_pair; rw [hu1pc, SG_PC_hash_pair]; decide
  have hu2reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hhp := hashPair_spec Base.codeAt_hashPair_sign u2 hu2pc
    (w0FtsNode S_UPPER lvl 0 pidx) pos (by unfold w0FtsNode TAG_FTS_NODE S_UPPER; omega) lt rt
    (by rw [hu2reg .x10 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval,
          hx8, hx19, show (13#64 : Word).toNat % 64 = 13 from rfl, show (36#64 : Word).toNat % 64 = 36 from rfl]
        exact w0UpperNode_bv lvl pidx hlvl (by omega))
    (by rw [hu2reg .x11 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval, hx4])
    (by rw [hu2reg .x14 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval,
          hx9, hx19, show (6#64 : Word).toNat % 64 = 6 from rfl]
        have h := bv_up_pair_addr curUseRcur pidx 0 (by omega) (by decide); simp only [BitVec.add_zero, show (0 < 32) = True from eq_true (by decide), ↓reduceIte] at h
        rw [h]; exact hlt.1)
    (by rw [hu2reg .x15 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval,
          hx9, hx19, show (6#64 : Word).toNat % 64 = 6 from rfl, bv_up_pair_addr curUseRcur pidx 8 (by omega) (by decide)]; exact hlt.2.1)
    (by rw [hu2reg .x16 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval,
          hx9, hx19, show (6#64 : Word).toNat % 64 = 6 from rfl, bv_up_pair_addr curUseRcur pidx 16 (by omega) (by decide)]; exact hlt.2.2)
    (by rw [hu2reg .x28 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval,
          hx9, hx19, show (6#64 : Word).toNat % 64 = 6 from rfl, bv_up_pair_addr curUseRcur pidx 32 (by omega) (by decide)]; simpa [BitVec.add_zero] using hrt.1)
    (by rw [hu2reg .x29 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval,
          hx9, hx19, show (6#64 : Word).toNat % 64 = 6 from rfl, bv_up_pair_addr curUseRcur pidx 40 (by omega) (by decide)]; exact hrt.2.1)
    (by rw [hu2reg .x30 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpPairPre.res, RegFile.get, E.eval, BinOp.eval,
          hx9, hx19, show (6#64 : Word).toNat % 64 = 6 from rfl, bv_up_pair_addr curUseRcur pidx 48 (by omega) (by decide)]; exact hrt.2.2)
  rw [pairQuery_eq_wireUpper] at hhp
  have hst02 : Steps signImage s 16 16 u2 := Steps.of_eq (hstP.trans hjal1) rfl rfl
  have hRunHP : SimRun signImage s (Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER lvl 0 pidx lt rt)) 36
      (fun u3 ans c =>
        (u3.pc = 0x247c#64 ∧
         u3.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
         u3.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
         u3.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
         RegsPreserved tmInnerClob s u3 ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s u3) ∧
        c.steps ≤ 36 ∧ c.cycles ≤ 35 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) := by
    refine (SimRun.steps_then hst02 hhp).conseq (le_refl _) ?_
    rintro u3 ans c ⟨c', ⟨hu3pc, hm0, hm1, hm2, _, hregHP, hmemHP, rfl⟩, _, rfl⟩ _
    have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2reg r (by intro h; subst h; simp at hr)
    have hreg03 : RegsPreserved tmInnerClob s u3 :=
      hreg01.trans (hu2p.trans hregHP (by unfold tmInnerClob; decide) (by unfold hashPairClob tmInnerClob; decide)) (fun _ h => h) (fun _ h => h)
    refine ⟨⟨by rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide,
      hm0, hm1, hm2, hreg03, fun a ha => by rw [hmemHP a ha, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01 a]⟩,
      by simp [ExecCost.add], by simp [ExecCost.add]; omega, by simp [ExecCost.add], by simp [ExecCost.add]⟩
  refine simRun_bind_cost hRunHP (m₂ := 26) (y₂ := 29) (b₂ := 0) (k₂ := 0)
    fun u3 ans ⟨hu3pc, hm0, hm1, hm2, hreg03, hmem03⟩ => by
    have hsubHA : CodeAt signImage 0x247c#64 fsBlkUpHoutArgs := up_code_sub (lo := 29) (len := 2) (by decide)
    have hstHA : Steps signImage u3 2 2 (fsSymUpHoutArgs.res.st.toState u3 (fsSymUpHoutArgs.res.pc.eval u3)) :=
      Steps.of_eq (symRun_sound fsSymUpHoutArgs hsubHA u3 hu3pc trivial) rfl rfl
    set u4 := fsSymUpHoutArgs.res.st.toState u3 (fsSymUpHoutArgs.res.pc.eval u3) with hu4
    have hu4pc : u4.pc = 0x2484#64 := by simp only [hu4, SymState.toState_pc, fsSymUpHoutArgs.res, E.eval]
    have hreg34 : RegsPreserved tmInnerClob u3 u4 := SymState.regsPreserved fsPresUpHoutArgs u3 _
    have hmem34 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil fsNilUpHoutArgs u3 _
    have hjal2 := up_jal_ra_at (lo := 31) (w := 0xefdfe0ef#32) (off := 0x1feefc#21) (by decide) rfl rfl u4 hu4pc
    set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1feefc#21) with hu5
    have hu5pc : u5.pc = SG_PC_hout_red := by change u4.pc + signExtend21 0x1feefc#21 = _; rw [hu4pc, SG_PC_hout_red]; decide
    have hu5reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
      rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    obtain ⟨u6, hstHR, hu6pc, hu6_14, hu6_15, hu6_16, hregHR, hmemHR⟩ :=
      houtRed_merkle_spec Base.codeAt_houtRed_sign u5 hu5pc ans
        (by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34, hm0])
        (by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34, hm1])
        (by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34, hm2])
        (by rw [hu5reg .x10 (by decide)]; simp only [hu4, SymState.toState_getReg, fsSymUpHoutArgs.res, RegFile.get, E.eval, BinOp.eval])
        (by rw [hu5reg .x11 (by decide)]; simp only [hu4, SymState.toState_getReg, fsSymUpHoutArgs.res, RegFile.get, E.eval, BinOp.eval])
    have hu6pc' : u6.pc = 0x2488#64 := by
      rw [hu6pc, hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc]; decide
    have hu5p : RegsPreserved [.x1] u4 u5 := fun r hr => hu5reg r (by intro h; subst h; simp at hr)
    have hreg06 : RegsPreserved tmInnerClob s u6 :=
      hreg03.trans (hreg34.trans (hu5p.trans hregHR (by unfold tmInnerClob; decide) (by unfold houtRedClob tmInnerClob; decide)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hu6_18 : u6.getReg .x18 = BitVec.ofNat 64 nPairs := (hreg06 .x18 (by decide)).trans hx18
    have hu6_19 : u6.getReg .x19 = BitVec.ofNat 64 pidx := (hreg06 .x19 (by decide)).trans hx19
    have hsubN : CodeAt signImage 0x2488#64 fsBlkUpPairNext := up_code_sub (lo := 32) (len := 8) (by decide)
    have hoblN : fsSymUpPairNext.res.obligs u6 := by
      have hv : ∀ off ≤ 16, off % 8 = 0 → accessValid (bufAddr (rowBuf false) pidx + BitVec.ofNat 64 off) 8 = true := by
        intro off hoff hoal; refine accessValid_of_nat _ 8 ?_ ?_
        · rw [bufAddr_add_toNat false pidx off (by omega) (by omega), rowBuf_toNat]; simp; unfold MEMORY_BYTES; omega
        · rw [bufAddr_add_toNat false pidx off (by omega) (by omega), rowBuf_toNat]; simp; omega
      simp only [Result.obligs, fsSymUpPairNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu6_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
        bv_rnext_off pidx 0 (by omega) (by decide), bv_rnext_off pidx 8 (by omega) (by decide),
        bv_rnext_off pidx 16 (by omega) (by decide)]
      simp only [hv 0 (by decide) (by decide), hv 8 (by decide) (by decide), hv 16 (by decide) (by decide), true_and, and_true]
    have hstN : Steps signImage u6 8 8 (fsSymUpPairNext.res.st.toState u6 (fsSymUpPairNext.res.pc.eval u6)) :=
      Steps.of_eq (symRun_sound fsSymUpPairNext hsubN u6 hu6pc' hoblN) rfl rfl
    set t := fsSymUpPairNext.res.st.toState u6 (fsSymUpPairNext.res.pc.eval u6) with ht
    have hreg6t : RegsPreserved [.x5, .x6, .x19] u6 t := SymState.regsPreserved fsPresUpPairNext u6 _
    have hreg0t : RegsPreserved (.x19 :: tmInnerClob) s t :=
      hreg06.trans hreg6t (by unfold tmInnerClob; decide) (by unfold tmInnerClob; decide)
    have hmem6t : MemEqOutside [(0xC000 + 32 * pidx, 0xC000 + 32 * pidx + 32)] u6 t :=
      SymState.memEqOutside _ _ (by
        intro kv hkv addr had
        have hdisj := had (0xC000 + 32 * pidx, 0xC000 + 32 * pidx + 32) List.mem_cons_self
        simp only [fsSymUpPairNext.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval, hu6_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
             bv_rnext_off pidx 0 (by omega) (by decide), bv_rnext_off pidx 8 (by omega) (by decide),
             bv_rnext_off pidx 16 (by omega) (by decide)]
           intro heq; have h := congrArg BitVec.toNat heq
           rw [bufAddr_add_toNat false pidx _ (by omega) (by decide), rowBuf_toNat] at h; simp at h; omega))
    have hadd1 : BitVec.ofNat 64 pidx + 1#64 = BitVec.ofNat 64 (pidx + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hba0 : (bufAddr (rowBuf false) pidx).toNat = 0xC000 + 32 * pidx := by
      have h := bufAddr_add_toNat false pidx 0 (by omega) (by decide)
      simp only [BitVec.add_zero, rowBuf_toNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; exact h
    have hne08 : bufAddr (rowBuf false) pidx ≠ bufAddr (rowBuf false) pidx + 8#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bufAddr_add_toNat false pidx 8 (by omega) (by decide), hba0, rowBuf_toNat] at this; simp at this
    have hne016 : bufAddr (rowBuf false) pidx ≠ bufAddr (rowBuf false) pidx + 16#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bufAddr_add_toNat false pidx 16 (by omega) (by decide), hba0, rowBuf_toNat] at this; simp at this
    have hne816 : bufAddr (rowBuf false) pidx + 8#64 ≠ bufAddr (rowBuf false) pidx + 16#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bufAddr_add_toNat false pidx 8 (by omega) (by decide), bufAddr_add_toNat false pidx 16 (by omega) (by decide)] at this; omega
    have htdst : BufSlotAt t (rowBuf false) pidx (merkleNodeOf ans) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [ht, SymState.toState_getMem, fsSymUpPairNext.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu6_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_rnext_off pidx 0 (by omega) (by decide), bv_rnext_off pidx 8 (by omega) (by decide),
          bv_rnext_off pidx 16 (by omega) (by decide), BitVec.add_zero, hne08, hne016, ite_false, ite_true]; exact hu6_14
      · simp only [ht, SymState.toState_getMem, fsSymUpPairNext.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu6_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_rnext_off pidx 0 (by omega) (by decide), bv_rnext_off pidx 8 (by omega) (by decide),
          bv_rnext_off pidx 16 (by omega) (by decide), BitVec.add_zero, hne816, ite_false, ite_true]; exact hu6_15
      · simp only [ht, SymState.toState_getMem, fsSymUpPairNext.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu6_19, show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_rnext_off pidx 0 (by omega) (by decide), bv_rnext_off pidx 8 (by omega) (by decide),
          bv_rnext_off pidx 16 (by omega) (by decide), BitVec.add_zero, ite_true]; exact hu6_16
    have hstAll : Steps signImage u3 26 29 t := Steps.of_eq (((hstHA.trans hjal2).trans hstHR).trans hstN) rfl rfl
    exact simRun_of_steps_val_post ans hstAll
      ⟨by simp only [ht, SymState.toState_pc, fsSymUpPairNext.res, E.eval, CmpOp.eval, BinOp.eval, hu6_18, hu6_19, hadd1,
            bv_ult_nat_iff (a := pidx + 1) (b := nPairs) (by omega) (by omega)]; by_cases hlt : pidx + 1 < nPairs <;> simp [hlt],
       (hreg0t .x4 (by decide)).trans hx4, (hreg0t .x8 (by decide)).trans hx8,
       (hreg0t .x9 (by decide)).trans hx9, (hreg0t .x18 (by decide)).trans hx18,
       by simp only [ht, SymState.toState_getReg, fsSymUpPairNext.res, RegFile.get, E.eval, BinOp.eval, hu6_19, hadd1],
       hreg0t, htdst,
       fun a ha => by
         rw [hmem6t a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)), hmemHR a,
           hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34 a,
           hmem03 a (fun r hr => ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp))]⟩

/-- Auth sibling copy helper (`0x2414#64` -> `0x243c#64` for `lvl ∈ {0, 1}`). -/
private theorem fsUpAuth_steps
    (u0 lvl : Nat) (curUseRcur : Bool) (auth : Node)
    (hu0 : u0 < 8) (hlvl : lvl < 2)
    (s : MachineState) (hpc : s.pc = 0x2414#64)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 lvl)
    (hx9 : s.getReg .x9 = rowBuf curUseRcur)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 u0)
    (hauth : BufSlotAt s (rowBuf curUseRcur) ((u0 / 2 ^ lvl) ^^^ 1) auth) :
    ∃ t : MachineState, Steps signImage s 18 18 t ∧
      t.pc = 0x243c#64 ∧ t.getReg .x19 = 0#64 ∧
      NarrSlotAt t (137 + lvl) auth ∧
      RegsPreserved (.x19 :: tmInnerClob) s t ∧
      MemEqOutside [(0x2000 + 32 * (137 + lvl), 0x2000 + 32 * (137 + lvl) + 32)] s t := by
  have hidxLt : (u0 / 2 ^ lvl) ^^^ 1 < 8 := by
    have : u0 / 2 ^ lvl < 8 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu0
    exact Nat.xor_lt_two_pow this (by decide : 1 < 2 ^ 3)
  have hsh : ((BitVec.ofNat 64 u0 >>> ((BitVec.ofNat 64 lvl).toNat % 64)) ^^^ 1#64) = BitVec.ofNat 64 ((u0 / 2 ^ lvl) ^^^ 1) := by
    have hdivLt : u0 / 2 ^ lvl < 2 ^ 64 := lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu0) (by decide)
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), bv_shr_ofNat (by omega), bv_xor_one_ofNat hdivLt]
  have haddr : ∀ off ≤ 16, (((BitVec.ofNat 64 ((u0 / 2 ^ lvl) ^^^ 1) <<< 5) + rowBuf curUseRcur) + BitVec.ofNat 64 off) =
      bufAddr (rowBuf curUseRcur) ((u0 / 2 ^ lvl) ^^^ 1) + BitVec.ofNat 64 off := fun off hoff => by
    congr 1; unfold bufAddr; rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hsubA : CodeAt signImage 0x2414#64 fsBlkUpAuthPre := up_code_sub (lo := 3) (len := 8) (by decide)
  have hoblA : fsSymUpAuthPre.res.obligs s := by
    have hv : ∀ off ≤ 16, off % 8 = 0 → accessValid (bufAddr (rowBuf curUseRcur) ((u0 / 2 ^ lvl) ^^^ 1) + BitVec.ofNat 64 off) 8 = true := by
      intro off hoff hoal; refine accessValid_of_nat _ 8 ?_ ?_
      · rw [bufAddr_add_toNat curUseRcur _ off (by omega) (by omega), rowBuf_toNat]; cases curUseRcur <;> simp <;> unfold MEMORY_BYTES <;> omega
      · rw [bufAddr_add_toNat curUseRcur _ off (by omega) (by omega), rowBuf_toNat]; cases curUseRcur <;> simp <;> omega
    simp only [Result.obligs, fsSymUpAuthPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx8, hx9, hx23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh, BitVec.add_zero]
    have h0 := haddr 0 (by decide); simp only [BitVec.add_zero] at h0
    rw [h0]
    simp only [show accessValid (bufAddr (rowBuf curUseRcur) ((u0 / 2 ^ lvl) ^^^ 1)) 8 = true from by simpa [BitVec.add_zero] using hv 0 (by decide) (by decide),
      hv 8 (by decide) (by decide), hv 16 (by decide) (by decide), true_and, and_true]
  have hstA : Steps signImage s 8 8 (fsSymUpAuthPre.res.st.toState s (fsSymUpAuthPre.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound fsSymUpAuthPre hsubA s hpc hoblA) rfl rfl
  set u1 := fsSymUpAuthPre.res.st.toState s (fsSymUpAuthPre.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x2434#64 := by simp only [hu1, SymState.toState_pc, fsSymUpAuthPre.res, E.eval]
  have hreg01 : RegsPreserved tmInnerClob s u1 := SymState.regsPreserved fsPresUpAuthPre s _
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil fsNilUpAuthPre s _
  have hjal := up_jal_ra_at (lo := 11) (w := 0x8b0ff0ef#32) (off := 0x1ff0b0#21) (by decide) rfl rfl u1 hu1pc
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1ff0b0#21) with hu2
  have hu2pc : u2.pc = SG_PC_write_narr := by change u1.pc + signExtend21 0x1ff0b0#21 = _; rw [hu1pc, SG_PC_write_narr]; decide
  have hu2reg : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have ha10 : u2.getReg .x10 = BitVec.ofNat 64 (137 + lvl) := by
    rw [hu2reg .x10 (by decide)]
    simp only [hu1, SymState.toState_getReg, fsSymUpAuthPre.res, RegFile.get, E.eval, BinOp.eval, hx8]
    rw [show (137#64 : Word) = BitVec.ofNat 64 137 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  obtain ⟨u3, hstWN, hu3pc, hm0, hm8, hm16, hm24, hregWN, hmemWN⟩ :=
    writeNarr_spec Base.codeAt_writeNarr_sign u2 hu2pc (137 + lvl) (by omega) ha10
  have hu3pc' : u3.pc = 0x2438#64 := by
    rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]; decide
  have hsubI : CodeAt signImage 0x2438#64 fsBlkUpPairInit := up_code_sub (lo := 12) (len := 1) (by decide)
  have hstI : Steps signImage u3 1 1 (fsSymUpPairInit.res.st.toState u3 (fsSymUpPairInit.res.pc.eval u3)) :=
    Steps.of_eq (symRun_sound fsSymUpPairInit hsubI u3 hu3pc' trivial) rfl rfl
  set t := fsSymUpPairInit.res.st.toState u3 (fsSymUpPairInit.res.pc.eval u3) with ht
  have hreg3t : RegsPreserved [.x19] u3 t := SymState.regsPreserved fsPresUpPairInit u3 _
  have hmem3t : ∀ a, t.getMem a = u3.getMem a := SymState.memEq_of_nil fsNilUpPairInit u3 _
  have hu2p : RegsPreserved [.x1] u1 u2 := fun r hr => hu2reg r (by intro h; subst h; simp at hr)
  have hreg03 : RegsPreserved tmInnerClob s u3 :=
    hreg01.trans (hu2p.trans hregWN (by unfold tmInnerClob; decide) (by unfold writeNarrClob tmInnerClob; decide)) (fun _ h => h) (fun _ h => h)
  have h0 := haddr 0 (by decide); simp only [BitVec.add_zero] at h0
  have hu2_14 : u2.getReg .x14 = nodeLo0 auth := by
    rw [hu2reg .x14 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpAuthPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx9, hx23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh, h0]; exact hauth.1
  have hu2_15 : u2.getReg .x15 = nodeLo1 auth := by
    rw [hu2reg .x15 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpAuthPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx9, hx23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh, haddr 8 (by decide)]; exact hauth.2.1
  have hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit auth) := by
    rw [hu2reg .x16 (by decide)]; simp only [hu1, SymState.toState_getReg, fsSymUpAuthPre.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx9, hx23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh, haddr 16 (by decide)]; exact hauth.2.2
  refine ⟨t, Steps.of_eq (((hstA.trans hjal).trans hstWN).trans hstI) rfl rfl,
    by simp only [ht, SymState.toState_pc, fsSymUpPairInit.res, E.eval],
    by simp only [ht, SymState.toState_getReg, fsSymUpPairInit.res, RegFile.get, E.eval],
    ⟨by rw [hmem3t, hm0, hu2_14], by rw [hmem3t, hm8, hu2_15], by rw [hmem3t, hm16, hu2_16], by rw [hmem3t, hm24]⟩,
    hreg03.trans hreg3t (by unfold tmInnerClob; decide) (by unfold tmInnerClob; decide),
    fun a ha => by rw [hmem3t a, hmemWN a ha, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem01 a]⟩

private theorem ftsUpperSignM_eq (pos u0 : Nat) (lvl0 : List Node) :
    Scheme.ftsUpperSignM pos u0 lvl0 =
    (Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 0 (lvl0.getD 0 0) (lvl0.getD 1 0)) >>= fun ans0 =>
     Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 1 (lvl0.getD 2 0) (lvl0.getD 3 0)) >>= fun ans1 =>
     Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 2 (lvl0.getD 4 0) (lvl0.getD 5 0)) >>= fun ans2 =>
     Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 3 (lvl0.getD 6 0) (lvl0.getD 7 0)) >>= fun ans3 =>
     Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 1 0 0 (merkleNodeOf ans0) (merkleNodeOf ans1)) >>= fun ansB0 =>
     Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 1 0 1 (merkleNodeOf ans2) (merkleNodeOf ans3)) >>= fun ansB1 =>
     pure ((merkleNodeOf ansB0, merkleNodeOf ansB1),
       [lvl0.getD (u0 ^^^ 1) 0,
        [merkleNodeOf ans0, merkleNodeOf ans1, merkleNodeOf ans2, merkleNodeOf ans3].getD ((u0 / 2) ^^^ 1) 0,
        [merkleNodeOf ansB0, merkleNodeOf ansB1].getD ((u0 / 4) ^^^ 1) 0])) := rfl

/-- Full upper `u = 3` Merkle reduction (`0x2408#64` -> `0x2504#64`, `6` blocks). -/
private theorem ftsUpperSign_spec
    (pos u0 : Nat) (lvl0 : List Node)
    (hpos : pos < 2 ^ 37) (hu0 : u0 < 8) (hlen : lvl0.length = 8)
    (s : MachineState) (hpc : s.pc = 0x2408#64)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 u0)
    (hlvl0 : ∀ i < 8, RcurSlotAt s i (lvl0.getD i 0) ∧ InMerkle (lvl0.getD i 0)) :
    SimRun signImage s (Scheme.ftsUpperSignM pos u0 lvl0) 460
      (fun t res c =>
        (t.pc = 0x2504#64 ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         ChildAt t res.1.1 res.1.2 ∧
         res.2.length = 3 ∧
         (∀ i : Fin 3, NarrSlotAt t (137 + i.val) (res.2.getD i.val 0) ∧ InMerkle (res.2.getD i.val 0)) ∧
         RegsPreserved fsUpClob s t ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0),
           (0x3120, 0x3180), (0xC000, 0x10000)] s t) ∧
        c.steps ≤ 460 ∧ c.cycles ≤ 480 + 6 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 6 ∧ c.calls = 6) := by
  have hsubI : CodeAt signImage 0x2408#64 fsBlkUpInit := up_code_sub (lo := 0) (len := 3) (by decide)
  have hstI : Steps signImage s 3 3 (fsSymUpInit.res.st.toState s (fsSymUpInit.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound fsSymUpInit hsubI s hpc trivial) rfl rfl
  set uI := fsSymUpInit.res.st.toState s (fsSymUpInit.res.pc.eval s) with huI
  have hregI : RegsPreserved fsUpClob s uI := SymState.regsPreserved fsPresUpInit s _
  have hmemI : ∀ a, uI.getMem a = s.getMem a := SymState.memEq_of_nil fsNilUpInit s _
  have hbuf0 : ∀ i < 8, BufSlotAt uI (rowBuf true) i (lvl0.getD i 0) := fun i hi => by
    have h := (hlvl0 i hi).1
    have h' : BufSlotAt s (rowBuf true) i (lvl0.getD i 0) := by simpa [BufSlotAt, RcurSlotAt, bufAddr_rcur i (by omega)] using h
    exact bufSlotAt_of_frame (rs := []) h' (fun a _ => hmemI a) (fun _ h => by cases h) (by omega)
  have hu0xor : u0 ^^^ 1 < 8 := Nat.xor_lt_two_pow hu0 (by decide : 1 < 2 ^ 3)
  obtain ⟨uA0, hstA0, huA0pc, huA0_19, hn137, hregIA0, hmemIA0⟩ :=
    fsUpAuth_steps u0 0 true (lvl0.getD (u0 ^^^ 1) 0) hu0 (by decide) uI
      (by simp only [huI, SymState.toState_pc, fsSymUpInit.res, E.eval])
      (by simp only [huI, SymState.toState_getReg, fsSymUpInit.res, RegFile.get, E.eval])
      (by simp only [huI, SymState.toState_getReg, fsSymUpInit.res, RegFile.get, E.eval]; rfl)
      ((hregI .x23 (by decide)).trans hx23) (by simpa using hbuf0 (u0 ^^^ 1) hu0xor)
  have hreg0A0 : RegsPreserved fsUpClob s uA0 := hregI.trans hregIA0 (fun _ h => h) (by unfold fsUpClob tmInnerClob; decide)
  have hmem0A0 : MemEqOutside [(0x3120, 0x3180)] s uA0 := fun a ha => by
    rw [hmemIA0 a (fun r hr => by simp at hr; subst hr; rcases ha (0x3120, 0x3180) List.mem_cons_self with h1 | h2 <;> [left; right] <;> omega), hmemI a]
  have hbufA0 : ∀ i < 8, BufSlotAt uA0 (rowBuf true) i (lvl0.getD i 0) := fun i hi =>
    bufSlotAt_of_frame (hbuf0 i hi) hmemIA0 (fun r hr => by simp at hr; subst hr; right; rw [rowBuf_toNat]; simp; omega) (by omega)
  have huA0_4 : uA0.getReg .x4 = BitVec.ofNat 64 pos := (hreg0A0 .x4 (by decide)).trans hx4
  have huA0_8 : uA0.getReg .x8 = 0#64 := (hregIA0 .x8 (by decide)).trans (by simp only [huI, SymState.toState_getReg, fsSymUpInit.res, RegFile.get, E.eval])
  have huA0_9 : uA0.getReg .x9 = rowBuf true := (hregIA0 .x9 (by decide)).trans (by simp only [huI, SymState.toState_getReg, fsSymUpInit.res, RegFile.get, E.eval]; rfl)
  have huA0_18 : uA0.getReg .x18 = 4#64 := (hregIA0 .x18 (by decide)).trans (by simp only [huI, SymState.toState_getReg, fsSymUpInit.res, RegFile.get, E.eval])
  -- Level 0: 4 pairs `a0, a1, a2, a3`
  rw [ftsUpperSignM_eq]
  have hp0 := simRun_steps_then_cost (Steps.of_eq (hstI.trans hstA0) rfl rfl)
    (fsUpPair_spec pos 0 0 4 true (lvl0.getD 0 0) (lvl0.getD 1 0) hpos (by decide) (by decide) (by decide)
      uA0 huA0pc huA0_4 huA0_8 huA0_9 huA0_18 huA0_19 (hbufA0 0 (by decide)) (hbufA0 1 (by decide)))
  have hsubClob : ∀ r, r ∈ (.x19 :: tmInnerClob) → r ∈ fsUpClob := by unfold fsUpClob tmInnerClob; decide
  have hres : SimRun signImage s
      (Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 0 (lvl0.getD 0 0) (lvl0.getD 1 0)) >>= fun ans0 =>
       Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 1 (lvl0.getD 2 0) (lvl0.getD 3 0)) >>= fun ans1 =>
       Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 2 (lvl0.getD 4 0) (lvl0.getD 5 0)) >>= fun ans2 =>
       Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 0 0 3 (lvl0.getD 6 0) (lvl0.getD 7 0)) >>= fun ans3 =>
       Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 1 0 0 (merkleNodeOf ans0) (merkleNodeOf ans1)) >>= fun ansB0 =>
       Lib.FiniteTable.hQuery (wireFtsNode pos S_UPPER 1 0 1 (merkleNodeOf ans2) (merkleNodeOf ans3)) >>= fun ansB1 =>
       pure ((merkleNodeOf ansB0, merkleNodeOf ansB1),
         [lvl0.getD (u0 ^^^ 1) 0,
          [merkleNodeOf ans0, merkleNodeOf ans1, merkleNodeOf ans2, merkleNodeOf ans3].getD ((u0 / 2) ^^^ 1) 0,
          [merkleNodeOf ansB0, merkleNodeOf ansB1].getD ((u0 / 4) ^^^ 1) 0]))
      ((21 + 62) + 377)
      (fun t (res : (Node × Node) × List Node) c =>
        (t.pc = 0x2504#64 ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         ChildAt t res.1.1 res.1.2 ∧
         res.2.length = 3 ∧
         (∀ i : Fin 3, NarrSlotAt t (137 + i.val) (res.2.getD i.val 0) ∧ InMerkle (res.2.getD i.val 0)) ∧
         RegsPreserved fsUpClob s t ∧
         MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0),
           (0x3120, 0x3180), (0xC000, 0x10000)] s t) ∧
        c.steps ≤ (21 + 62) + 377 ∧
        c.cycles ≤ (21 + (64 + ORACLE_QUERY_RISCV_CYCLES)) + (395 + 5 * ORACLE_QUERY_RISCV_CYCLES) ∧
        c.blocks = 1 + 5 ∧ c.calls = 1 + 5) :=
    simRun_bind_cost hp0 (m₂ := 377) (y₂ := 395 + 5 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 5) (k₂ := 5)
    fun uP1 ans0 ⟨huP1pc, huP1_4, huP1_8, huP1_9, huP1_18, huP1_19, hregP0, ha0, hmP0⟩ => by
    simp only [show (0 + 1 < 4) = True from eq_true (by decide), ↓reduceIte] at huP1pc
    have hbufP1 : ∀ i < 8, BufSlotAt uP1 (rowBuf true) i (lvl0.getD i 0) := fun i hi =>
      bufSlotAt_of_frame (hbufA0 i hi) hmP0 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by omega)
    have hp1 := fsUpPair_spec pos 0 1 4 true (lvl0.getD 2 0) (lvl0.getD 3 0) hpos (by decide) (by decide) (by decide)
      uP1 huP1pc huP1_4 huP1_8 huP1_9 huP1_18 huP1_19 (hbufP1 2 (by decide)) (hbufP1 3 (by decide))
    refine (simRun_bind_cost hp1 (m₂ := 315) (y₂ := 331 + 4 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 4) (k₂ := 4)
      fun uP2 ans1 ⟨huP2pc, huP2_4, huP2_8, huP2_9, huP2_18, huP2_19, hregP1, ha1, hmP1⟩ => by
      simp only [show (1 + 1 < 4) = True from eq_true (by decide), ↓reduceIte] at huP2pc
      have hbufP2 : ∀ i < 8, BufSlotAt uP2 (rowBuf true) i (lvl0.getD i 0) := fun i hi =>
        bufSlotAt_of_frame (hbufP1 i hi) hmP1 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by omega)
      have ha0_2 : BufSlotAt uP2 (rowBuf false) 0 (merkleNodeOf ans0) :=
        bufSlotAt_of_frame ha0 hmP1 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
      have hp2 := fsUpPair_spec pos 0 2 4 true (lvl0.getD 4 0) (lvl0.getD 5 0) hpos (by decide) (by decide) (by decide)
        uP2 huP2pc huP2_4 huP2_8 huP2_9 huP2_18 huP2_19 (hbufP2 4 (by decide)) (hbufP2 5 (by decide))
      refine (simRun_bind_cost hp2 (m₂ := 253) (y₂ := 267 + 3 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 3) (k₂ := 3)
        fun uP3 ans2 ⟨huP3pc, huP3_4, huP3_8, huP3_9, huP3_18, huP3_19, hregP2, ha2, hmP2⟩ => by
        simp only [show (2 + 1 < 4) = True from eq_true (by decide), ↓reduceIte] at huP3pc
        have hbufP3 : ∀ i < 8, BufSlotAt uP3 (rowBuf true) i (lvl0.getD i 0) := fun i hi =>
          bufSlotAt_of_frame (hbufP2 i hi) hmP2 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by omega)
        have ha0_3 : BufSlotAt uP3 (rowBuf false) 0 (merkleNodeOf ans0) :=
          bufSlotAt_of_frame ha0_2 hmP2 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
        have ha1_3 : BufSlotAt uP3 (rowBuf false) 1 (merkleNodeOf ans1) :=
          bufSlotAt_of_frame ha1 hmP2 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
        have hp3 := fsUpPair_spec pos 0 3 4 true (lvl0.getD 6 0) (lvl0.getD 7 0) hpos (by decide) (by decide) (by decide)
          uP3 huP3pc huP3_4 huP3_8 huP3_9 huP3_18 huP3_19 (hbufP3 6 (by decide)) (hbufP3 7 (by decide))
        refine (simRun_bind_cost hp3 (m₂ := 191) (y₂ := 203 + 2 * ORACLE_QUERY_RISCV_CYCLES) (b₂ := 2) (k₂ := 2)
          fun uP4 ans3 ⟨huP4pc, huP4_4, huP4_8, _, huP4_18, _, hregP3, ha3, hmP3⟩ => by
          simp only [show (3 + 1 < 4) = False from eq_false (by decide), ↓reduceIte] at huP4pc
          have ha0_4 : BufSlotAt uP4 (rowBuf false) 0 (merkleNodeOf ans0) :=
            bufSlotAt_of_frame ha0_3 hmP3 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
          have ha1_4 : BufSlotAt uP4 (rowBuf false) 1 (merkleNodeOf ans1) :=
            bufSlotAt_of_frame ha1_3 hmP3 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
          have ha2_4 : BufSlotAt uP4 (rowBuf false) 2 (merkleNodeOf ans2) :=
            bufSlotAt_of_frame ha2 hmP3 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
          -- Level 0 -> Level 1 transition (`fsSymUpLvlNext`, 5 steps) + `fsUpAuth_steps` (lvl=1, 18 steps)
          have hsubLN : CodeAt signImage 0x24a8#64 fsBlkUpLvlNext := up_code_sub (lo := 40) (len := 5) (by decide)
          have hstLN1 : Steps signImage uP4 5 5 (fsSymUpLvlNext.res.st.toState uP4 (fsSymUpLvlNext.res.pc.eval uP4)) :=
            Steps.of_eq (symRun_sound fsSymUpLvlNext hsubLN uP4 huP4pc trivial) rfl rfl
          set uL1 := fsSymUpLvlNext.res.st.toState uP4 (fsSymUpLvlNext.res.pc.eval uP4) with huL1
          have hregLN1 : RegsPreserved [.x5, .x8, .x9, .x18] uP4 uL1 := SymState.regsPreserved fsPresUpLvlNext uP4 _
          have hmemLN1 : ∀ a, uL1.getMem a = uP4.getMem a := SymState.memEq_of_nil fsNilUpLvlNext uP4 _
          have hreg0P4 : RegsPreserved fsUpClob s uP4 :=
            (((hreg0A0.trans hregP0 (fun _ h => h) hsubClob).trans hregP1 (fun _ h => h) hsubClob).trans hregP2 (fun _ h => h) hsubClob).trans hregP3 (fun _ h => h) hsubClob
          have hreg0L1 : RegsPreserved fsUpClob s uL1 := hreg0P4.trans hregLN1 (fun _ h => h) (by unfold fsUpClob; decide)
          have hlvl1_at : ∀ i < 4, BufSlotAt uL1 (rowBuf false) i ([merkleNodeOf ans0, merkleNodeOf ans1, merkleNodeOf ans2, merkleNodeOf ans3].getD i 0) := by
            intro i hi
            rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl
            · exact bufSlotAt_of_frame (rs := []) ha0_4 (fun a _ => hmemLN1 a) (fun _ h => by cases h) (by decide)
            · exact bufSlotAt_of_frame (rs := []) ha1_4 (fun a _ => hmemLN1 a) (fun _ h => by cases h) (by decide)
            · exact bufSlotAt_of_frame (rs := []) ha2_4 (fun a _ => hmemLN1 a) (fun _ h => by cases h) (by decide)
            · exact bufSlotAt_of_frame (rs := []) ha3 (fun a _ => hmemLN1 a) (fun _ h => by cases h) (by decide)
          have hauth1Idx : (u0 / 2) ^^^ 1 < 4 := Nat.xor_lt_two_pow (by omega : u0 / 2 < 4) (by decide : 1 < 2 ^ 2)
          obtain ⟨uA1, hstA1, huA1pc, huA1_19, hn138, hregL1A1, hmemL1A1⟩ :=
            fsUpAuth_steps u0 1 false ([merkleNodeOf ans0, merkleNodeOf ans1, merkleNodeOf ans2, merkleNodeOf ans3].getD ((u0 / 2) ^^^ 1) 0) hu0 (by decide) uL1
              (by simp only [huL1, SymState.toState_pc, fsSymUpLvlNext.res, E.eval, BinOp.eval, huP4_8]; decide)
              (by simp only [huL1, SymState.toState_getReg, fsSymUpLvlNext.res, RegFile.get, E.eval, BinOp.eval, huP4_8]; rfl)
              (by simp only [huL1, SymState.toState_getReg, fsSymUpLvlNext.res, RegFile.get, E.eval]; rfl)
              ((hreg0L1 .x23 (by decide)).trans hx23) (by simpa using hlvl1_at ((u0 / 2) ^^^ 1) hauth1Idx)
          have hreg0A1 : RegsPreserved fsUpClob s uA1 := hreg0L1.trans hregL1A1 (fun _ h => h) hsubClob
          have hlvl1_A1 : ∀ i < 4, BufSlotAt uA1 (rowBuf false) i ([merkleNodeOf ans0, merkleNodeOf ans1, merkleNodeOf ans2, merkleNodeOf ans3].getD i 0) :=
            fun i hi => bufSlotAt_of_frame (hlvl1_at i hi) hmemL1A1 (fun r hr => by simp at hr; subst hr; right; rw [rowBuf_toNat]; simp; omega) (by omega)
          have huA1_8 : uA1.getReg .x8 = 1#64 := (hregL1A1 .x8 (by decide)).trans (by simp only [huL1, SymState.toState_getReg, fsSymUpLvlNext.res, RegFile.get, E.eval, BinOp.eval, huP4_8]; rfl)
          have huA1_9 : uA1.getReg .x9 = rowBuf false := (hregL1A1 .x9 (by decide)).trans (by simp only [huL1, SymState.toState_getReg, fsSymUpLvlNext.res, RegFile.get, E.eval]; rfl)
          have huA1_18 : uA1.getReg .x18 = 2#64 := (hregL1A1 .x18 (by decide)).trans (by simp only [huL1, SymState.toState_getReg, fsSymUpLvlNext.res, RegFile.get, E.eval, BinOp.eval, huP4_18]; rfl)
          -- Level 1: 2 pairs `b0, b1`
          have hq0 := simRun_steps_then_cost (Steps.of_eq (hstLN1.trans hstA1) rfl rfl)
            (fsUpPair_spec pos 1 0 2 false (merkleNodeOf ans0) (merkleNodeOf ans1) hpos (by decide) (by decide) (by decide)
              uA1 huA1pc ((hreg0A1 .x4 (by decide)).trans hx4) huA1_8 huA1_9 huA1_18 huA1_19
              (hlvl1_A1 0 (by decide)) (hlvl1_A1 1 (by decide)))
          refine (simRun_bind_cost hq0 (m₂ := 106) (y₂ := 110 + ORACLE_QUERY_RISCV_CYCLES) (b₂ := 1) (k₂ := 1)
            fun uQ1 ansB0 ⟨huQ1pc, huQ1_4, huQ1_8, huQ1_9, huQ1_18, huQ1_19, hregQ0, hb0, hmQ0⟩ => by
            simp only [show (0 + 1 < 2) = True from eq_true (by decide), ↓reduceIte] at huQ1pc
            have ha2_Q1 : BufSlotAt uQ1 (rowBuf false) 2 (merkleNodeOf ans2) :=
              bufSlotAt_of_frame (hlvl1_A1 2 (by decide)) hmQ0 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
            have ha3_Q1 : BufSlotAt uQ1 (rowBuf false) 3 (merkleNodeOf ans3) :=
              bufSlotAt_of_frame (hlvl1_A1 3 (by decide)) hmQ0 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
            have hq1 := fsUpPair_spec pos 1 1 2 false (merkleNodeOf ans2) (merkleNodeOf ans3) hpos (by decide) (by decide) (by decide)
              uQ1 huQ1pc huQ1_4 huQ1_8 huQ1_9 huQ1_18 huQ1_19 ha2_Q1 ha3_Q1
            refine (simRun_bind_cost hq1 (m₂ := 44) (y₂ := 46) (b₂ := 0) (k₂ := 0)
              fun uQ2 ansB1 ⟨huQ2pc, huQ2_4, huQ2_8, _, _, _, hregQ1, hb1, hmQ1⟩ => by
              simp only [show (1 + 1 < 2) = False from eq_false (by decide), ↓reduceIte] at huQ2pc
              have hb0_Q2 : BufSlotAt uQ2 (rowBuf false) 0 (merkleNodeOf ansB0) :=
                bufSlotAt_of_frame hb0 hmQ1 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> rw [rowBuf_toNat] <;> simp <;> omega) (by decide)
              -- Level 1 exit (`fsSymUpLvlNext`, 5 steps) + `auth2` (`8+1+8=17` steps) + `store_child` (`8+1+10=19` steps) = 41 steps!
              have hstLN2 : Steps signImage uQ2 5 5 (fsSymUpLvlNext.res.st.toState uQ2 (fsSymUpLvlNext.res.pc.eval uQ2)) :=
                Steps.of_eq (symRun_sound fsSymUpLvlNext hsubLN uQ2 huQ2pc trivial) rfl rfl
              set uL2 := fsSymUpLvlNext.res.st.toState uQ2 (fsSymUpLvlNext.res.pc.eval uQ2) with huL2
              have hregLN2 : RegsPreserved [.x5, .x8, .x9, .x18] uQ2 uL2 := SymState.regsPreserved fsPresUpLvlNext uQ2 _
              have hmemLN2 : ∀ a, uL2.getMem a = uQ2.getMem a := SymState.memEq_of_nil fsNilUpLvlNext uQ2 _
              have hreg0L2 : RegsPreserved fsUpClob s uL2 :=
                ((hreg0A1.trans hregQ0 (fun _ h => h) hsubClob).trans hregQ1 (fun _ h => h) hsubClob).trans hregLN2 (fun _ h => h) (by unfold fsUpClob; decide)
              have huL2pc : uL2.pc = 0x24bc#64 := by simp only [huL2, SymState.toState_pc, fsSymUpLvlNext.res, E.eval, BinOp.eval, huQ2_8]; decide
              have huL2_8 : uL2.getReg .x8 = 2#64 := by simp only [huL2, SymState.toState_getReg, fsSymUpLvlNext.res, RegFile.get, E.eval, BinOp.eval, huQ2_8]; rfl
              have huL2_9 : uL2.getReg .x9 = rowBuf false := by simp only [huL2, SymState.toState_getReg, fsSymUpLvlNext.res, RegFile.get, E.eval]; rfl
              have huL2_23 : uL2.getReg .x23 = BitVec.ofNat 64 u0 := (hreg0L2 .x23 (by decide)).trans hx23
              have hauth2Idx : (u0 / 4) ^^^ 1 < 2 := Nat.xor_lt_two_pow (by omega : u0 / 4 < 2) (by decide : 1 < 2 ^ 1)
              have hauth2At : BufSlotAt uL2 (rowBuf false) ((u0 / 4) ^^^ 1) ([merkleNodeOf ansB0, merkleNodeOf ansB1].getD ((u0 / 4) ^^^ 1) 0) := by
                rcases show (u0 / 4) ^^^ 1 = 0 ∨ (u0 / 4) ^^^ 1 = 1 by omega with h0 | h1
                · rw [h0]; exact bufSlotAt_of_frame (rs := []) hb0_Q2 (fun a _ => hmemLN2 a) (fun _ h => by cases h) (by decide)
                · rw [h1]; exact bufSlotAt_of_frame (rs := []) hb1 (fun a _ => hmemLN2 a) (fun _ h => by cases h) (by decide)
              -- `fsSymUpAuth2Pre` (8) + `jal write_narr` (1) + `write_narr` (8)
              have hsh2 : ((BitVec.ofNat 64 u0 >>> ((2#64 : Word).toNat % 64)) ^^^ 1#64) = BitVec.ofNat 64 ((u0 / 4) ^^^ 1) := by
                rw [show (2#64 : Word).toNat % 64 = 2 from rfl, bv_shr_ofNat (by omega), show (2 : Nat) ^ 2 = 4 from rfl, bv_xor_one_ofNat (by omega)]
              have haddr2 : ∀ off ≤ 16, (((BitVec.ofNat 64 ((u0 / 4) ^^^ 1) <<< 5) + rowBuf false) + BitVec.ofNat 64 off) =
                  bufAddr (rowBuf false) ((u0 / 4) ^^^ 1) + BitVec.ofNat 64 off := fun off _ => by
                unfold bufAddr rowBuf; apply BitVec.eq_of_toNat_eq
                simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_shiftLeft,
                  BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
              have hsubA2 : CodeAt signImage 0x24bc#64 fsBlkUpAuth2Pre := up_code_sub (lo := 45) (len := 8) (by decide)
              have hoblA2 : fsSymUpAuth2Pre.res.obligs uL2 := by
                have hv : ∀ off ≤ 16, off % 8 = 0 → accessValid (bufAddr (rowBuf false) ((u0 / 4) ^^^ 1) + BitVec.ofNat 64 off) 8 = true := by
                  intro off hoff hoal; refine accessValid_of_nat _ 8 ?_ ?_
                  · rw [bufAddr_add_toNat false _ off (by omega) (by omega), rowBuf_toNat]; simp; unfold MEMORY_BYTES; omega
                  · rw [bufAddr_add_toNat false _ off (by omega) (by omega), rowBuf_toNat]; simp; omega
                simp only [Result.obligs, fsSymUpAuth2Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  huL2_8, huL2_9, huL2_23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh2, BitVec.add_zero]
                have h0 := haddr2 0 (by decide); simp only [BitVec.add_zero] at h0
                rw [h0]
                simp only [show accessValid (bufAddr (rowBuf false) ((u0 / 4) ^^^ 1)) 8 = true from by simpa [BitVec.add_zero] using hv 0 (by decide) (by decide),
                  hv 8 (by decide) (by decide), hv 16 (by decide) (by decide), true_and, and_true]
              have hstA2 : Steps signImage uL2 8 8 (fsSymUpAuth2Pre.res.st.toState uL2 (fsSymUpAuth2Pre.res.pc.eval uL2)) :=
                Steps.of_eq (symRun_sound fsSymUpAuth2Pre hsubA2 uL2 huL2pc hoblA2) rfl rfl
              set uM1 := fsSymUpAuth2Pre.res.st.toState uL2 (fsSymUpAuth2Pre.res.pc.eval uL2) with huM1
              have huM1pc : uM1.pc = 0x24dc#64 := by simp only [huM1, SymState.toState_pc, fsSymUpAuth2Pre.res, E.eval]
              have hregM1 : RegsPreserved tmInnerClob uL2 uM1 := SymState.regsPreserved fsPresUpAuth2Pre uL2 _
              have hmemM1 : ∀ a, uM1.getMem a = uL2.getMem a := SymState.memEq_of_nil fsNilUpAuth2Pre uL2 _
              have hjalA2 := up_jal_ra_at (lo := 53) (w := 0x808ff0ef#32) (off := 0x1ff008#21) (by decide) rfl rfl uM1 huM1pc
              set uM2 := (uM1.setReg .x1 (uM1.pc + 4#64)).setPC (uM1.pc + signExtend21 0x1ff008#21) with huM2
              have huM2pc : uM2.pc = SG_PC_write_narr := by change uM1.pc + signExtend21 0x1ff008#21 = _; rw [huM1pc, SG_PC_write_narr]; decide
              have huM2reg : ∀ r, r ≠ .x1 → uM2.getReg r = uM1.getReg r := fun r hr => by
                rw [huM2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
              obtain ⟨uM3, hstWN2, huM3pc, hm20, hm28, hm216, hm224, hregWN2, hmemWN2⟩ :=
                writeNarr_spec Base.codeAt_writeNarr_sign uM2 huM2pc 139 (by decide)
                  (by rw [huM2reg .x10 (by decide)]; simp only [huM1, SymState.toState_getReg, fsSymUpAuth2Pre.res, RegFile.get, E.eval, BinOp.eval, huL2_8]; rfl)
              have huM3pc' : uM3.pc = 0x24e0#64 := by
                rw [huM3pc, huM2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), huM1pc]; decide
              have h0' := haddr2 0 (by decide); simp only [BitVec.add_zero] at h0'
              have hn139 : NarrSlotAt uM3 139 ([merkleNodeOf ansB0, merkleNodeOf ansB1].getD ((u0 / 4) ^^^ 1) 0) :=
                ⟨by rw [hm20, huM2reg .x14 (by decide)]; simp only [huM1, SymState.toState_getReg, fsSymUpAuth2Pre.res, RegFile.get, E.eval, BinOp.eval, huL2_8, huL2_9, huL2_23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh2, h0']; exact hauth2At.1,
                 by rw [hm28, huM2reg .x15 (by decide)]; simp only [huM1, SymState.toState_getReg, fsSymUpAuth2Pre.res, RegFile.get, E.eval, BinOp.eval, huL2_8, huL2_9, huL2_23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh2, haddr2 8 (by decide)]; exact hauth2At.2.1,
                 by rw [hm216, huM2reg .x16 (by decide)]; simp only [huM1, SymState.toState_getReg, fsSymUpAuth2Pre.res, RegFile.get, E.eval, BinOp.eval, huL2_8, huL2_9, huL2_23, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh2, haddr2 16 (by decide)]; exact hauth2At.2.2,
                 hm224⟩
              -- `fsSymUpChildPre` (8) + `jal store_child` (1) + `store_child` (10)
              have hb0_M3 : BufSlotAt uM3 (rowBuf false) 0 (merkleNodeOf ansB0) :=
                bufSlotAt_of_frame (bufSlotAt_of_frame (rs := []) hb0_Q2 (fun a _ => hmemLN2 a) (fun _ h => by cases h) (by decide))
                  (fun a ha => by rw [hmemWN2 a ha, huM2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM1 a])
                  (fun r hr => by simp at hr; subst hr; right; rw [rowBuf_toNat]; simp) (by decide)
              have hb1_M3 : BufSlotAt uM3 (rowBuf false) 1 (merkleNodeOf ansB1) :=
                bufSlotAt_of_frame (bufSlotAt_of_frame (rs := []) hb1 (fun a _ => hmemLN2 a) (fun _ h => by cases h) (by decide))
                  (fun a ha => by rw [hmemWN2 a ha, huM2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM1 a])
                  (fun r hr => by simp at hr; subst hr; right; rw [rowBuf_toNat]; simp) (by decide)
              have hsubC : CodeAt signImage 0x24e0#64 fsBlkUpChildPre := up_code_sub (lo := 54) (len := 8) (by decide)
              have hoblC : fsSymUpChildPre.res.obligs uM3 := by
                simp only [Result.obligs, fsSymUpChildPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                  accessValid, rangeValid, MEMORY_BYTES]
              have hstC : Steps signImage uM3 8 8 (fsSymUpChildPre.res.st.toState uM3 (fsSymUpChildPre.res.pc.eval uM3)) :=
                Steps.of_eq (symRun_sound fsSymUpChildPre hsubC uM3 huM3pc' hoblC) rfl rfl
              set uC1 := fsSymUpChildPre.res.st.toState uM3 (fsSymUpChildPre.res.pc.eval uM3) with huC1
              have huC1pc : uC1.pc = 0x2500#64 := by simp only [huC1, SymState.toState_pc, fsSymUpChildPre.res, E.eval]
              have hregC1 : RegsPreserved tmInnerClob uM3 uC1 := SymState.regsPreserved fsPresUpChildPre uM3 _
              have hmemC1 : ∀ a, uC1.getMem a = uM3.getMem a := SymState.memEq_of_nil fsNilUpChildPre uM3 _
              have hjalSC := up_jal_ra_at (lo := 62) (w := 0x804ff0ef#32) (off := 0x1ff004#21) (by decide) rfl rfl uC1 huC1pc
              set uC2 := (uC1.setReg .x1 (uC1.pc + 4#64)).setPC (uC1.pc + signExtend21 0x1ff004#21) with huC2
              have huC2pc : uC2.pc = SG_PC_store_child := by change uC1.pc + signExtend21 0x1ff004#21 = _; rw [huC1pc, SG_PC_store_child]; decide
              have huC2reg : ∀ r, r ≠ .x1 → uC2.getReg r = uC1.getReg r := fun r hr => by
                rw [huC2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
              have hb0a : bufAddr (rowBuf false) 0 = 0xC000#64 := rfl
              have hb1a : bufAddr (rowBuf false) 1 = 0xC020#64 := rfl
              obtain ⟨t, hstSC, htpc, htChild, hregSC, hmemSC⟩ :=
                storeChild_spec Base.codeAt_storeChild_sign uC2 huC2pc (merkleNodeOf ansB0) (merkleNodeOf ansB1) false
                  (by rw [huC2reg .x10 (by decide)]; simp only [huC1, SymState.toState_getReg, fsSymUpChildPre.res, RegFile.get, E.eval]; rfl)
                  (by rw [huC2reg .x14 (by decide)]; simp only [huC1, SymState.toState_getReg, fsSymUpChildPre.res, RegFile.get, E.eval]; simpa [hb0a] using hb0_M3.1)
                  (by rw [huC2reg .x15 (by decide)]; simp only [huC1, SymState.toState_getReg, fsSymUpChildPre.res, RegFile.get, E.eval]; simpa [hb0a] using hb0_M3.2.1)
                  (by rw [huC2reg .x16 (by decide)]; simp only [huC1, SymState.toState_getReg, fsSymUpChildPre.res, RegFile.get, E.eval]; simpa [hb0a] using hb0_M3.2.2)
                  (by rw [huC2reg .x28 (by decide)]; simp only [huC1, SymState.toState_getReg, fsSymUpChildPre.res, RegFile.get, E.eval]; simpa [hb1a] using hb1_M3.1)
                  (by rw [huC2reg .x29 (by decide)]; simp only [huC1, SymState.toState_getReg, fsSymUpChildPre.res, RegFile.get, E.eval]; simpa [hb1a] using hb1_M3.2.1)
                  (by rw [huC2reg .x30 (by decide)]; simp only [huC1, SymState.toState_getReg, fsSymUpChildPre.res, RegFile.get, E.eval]; simpa [hb1a] using hb1_M3.2.2)
              have htpc' : t.pc = 0x2504#64 := by
                rw [htpc, huC2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), huC1pc]; decide
              have huM2p : RegsPreserved [.x1] uM1 uM2 := fun r hr => huM2reg r (by intro h; subst h; simp at hr)
              have huC2p : RegsPreserved [.x1] uC1 uC2 := fun r hr => huC2reg r (by intro h; subst h; simp at hr)
              have hregAll : RegsPreserved fsUpClob s t := by
                have h1 : RegsPreserved tmInnerClob uL2 uM3 :=
                  hregM1.trans (huM2p.trans hregWN2 (by unfold tmInnerClob; decide) (by unfold writeNarrClob tmInnerClob; decide)) (fun _ h => h) (fun _ h => h)
                have h2 : RegsPreserved tmInnerClob uM3 t :=
                  hregC1.trans (huC2p.trans hregSC (by unfold tmInnerClob; decide) (by unfold storeChildClob tmInnerClob; decide)) (fun _ h => h) (fun _ h => h)
                exact hreg0L2.trans (h1.trans h2 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (by unfold fsUpClob tmInnerClob; decide)
              have hmemAll : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0),
                  (0x3120, 0x3180), (0xC000, 0x10000)] s t := by
                have liftP : ∀ {p : Nat} (hp : p < 4) {u v : MachineState},
                    MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0xC000 + 32 * p, 0xC000 + 32 * p + 32)] u v →
                    MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3120, 0x3180), (0xC000, 0x10000)] u v :=
                  fun {_} hp {_ _} hm => MemEqOutside.mono hm fun r hr => by
                    rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0xC000, 0x10000), by simp, by omega, by omega⟩
                have m0A0 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3120, 0x3180), (0xC000, 0x10000)] s uA0 :=
                  MemEqOutside.mono hmem0A0 fun r hr => by simp at hr; subst hr; exact ⟨(0x3120, 0x3180), by simp, le_refl _, le_refl _⟩
                have mL1A1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3120, 0x3180), (0xC000, 0x10000)] uL1 uA1 :=
                  MemEqOutside.mono hmemL1A1 fun r hr => by simp at hr; subst hr; exact ⟨(0x3120, 0x3180), by simp, by omega, by omega⟩
                have mWN2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3120, 0x3180), (0xC000, 0x10000)] uM2 uM3 :=
                  MemEqOutside.mono hmemWN2 fun r hr => by simp at hr; subst hr; exact ⟨(0x3120, 0x3180), by simp, by omega, by omega⟩
                have mSC : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3120, 0x3180), (0xC000, 0x10000)] uC2 t :=
                  MemEqOutside.mono hmemSC fun r hr => by simp at hr; subst hr; exact ⟨(0x1380, 0x13C0), by simp, le_refl _, le_refl _⟩
                intro a ha
                rw [mSC a ha, huC2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemC1 a,
                  mWN2 a ha, huM2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM1 a,
                  hmemLN2 a, liftP (by decide) hmQ1 a ha, liftP (by decide) hmQ0 a ha,
                  mL1A1 a ha, hmemLN1 a, liftP (by decide) hmP3 a ha, liftP (by decide) hmP2 a ha,
                  liftP (by decide) hmP1 a ha, liftP (by decide) hmP0 a ha, m0A0 a ha]
              have hmemA0_t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0),
                  (0x3140, 0x3180), (0xC000, 0x10000)] uA0 t := by
                have liftP : ∀ {p : Nat} (hp : p < 4) {u v : MachineState},
                    MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0xC000 + 32 * p, 0xC000 + 32 * p + 32)] u v →
                    MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3140, 0x3180), (0xC000, 0x10000)] u v :=
                  fun {_} hp {_ _} hm => MemEqOutside.mono hm fun r hr => by
                    rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0xC000, 0x10000), by simp, by omega, by omega⟩
                have mL1A1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3140, 0x3180), (0xC000, 0x10000)] uL1 uA1 :=
                  MemEqOutside.mono hmemL1A1 fun r hr => by simp at hr; subst hr; exact ⟨(0x3140, 0x3180), by simp, by omega, by omega⟩
                have mWN2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3140, 0x3180), (0xC000, 0x10000)] uM2 uM3 :=
                  MemEqOutside.mono hmemWN2 fun r hr => by simp at hr; subst hr; exact ⟨(0x3140, 0x3180), by simp, by omega, by omega⟩
                have mSC : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3140, 0x3180), (0xC000, 0x10000)] uC2 t :=
                  MemEqOutside.mono hmemSC fun r hr => by simp at hr; subst hr; exact ⟨(0x1380, 0x13C0), by simp, le_refl _, le_refl _⟩
                intro a ha
                rw [mSC a ha, huC2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemC1 a,
                  mWN2 a ha, huM2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM1 a,
                  hmemLN2 a, liftP (by decide) hmQ1 a ha, liftP (by decide) hmQ0 a ha,
                  mL1A1 a ha, hmemLN1 a, liftP (by decide) hmP3 a ha, liftP (by decide) hmP2 a ha,
                  liftP (by decide) hmP1 a ha, liftP (by decide) hmP0 a ha]
              have hmemA1_t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0),
                  (0x3160, 0x3180), (0xC000, 0x10000)] uA1 t := by
                have liftP : ∀ {p : Nat} (hp : p < 4) {u v : MachineState},
                    MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0xC000 + 32 * p, 0xC000 + 32 * p + 32)] u v →
                    MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3160, 0x3180), (0xC000, 0x10000)] u v :=
                  fun {_} hp {_ _} hm => MemEqOutside.mono hm fun r hr => by
                    rcases List.mem_cons.mp hr with rfl | h1; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_cons.mp h1 with rfl | h2; refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp
                    rcases List.mem_singleton.mp h2 with rfl; exact ⟨(0xC000, 0x10000), by simp, by omega, by omega⟩
                have mWN2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3160, 0x3180), (0xC000, 0x10000)] uM2 uM3 :=
                  MemEqOutside.mono hmemWN2 fun r hr => by simp at hr; subst hr; exact ⟨(0x3160, 0x3180), by simp, by omega, by omega⟩
                have mSC : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0), (0x3160, 0x3180), (0xC000, 0x10000)] uC2 t :=
                  MemEqOutside.mono hmemSC fun r hr => by simp at hr; subst hr; exact ⟨(0x1380, 0x13C0), by simp, le_refl _, le_refl _⟩
                intro a ha
                rw [mSC a ha, huC2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemC1 a,
                  mWN2 a ha, huM2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM1 a,
                  hmemLN2 a, liftP (by decide) hmQ1 a ha, liftP (by decide) hmQ0 a ha]
              have hn137t : NarrSlotAt t 137 (lvl0.getD (u0 ^^^ 1) 0) :=
                narrSlotAt_of_frame hn137 hmemA0_t (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | (left; omega) | (right; omega)) (by decide)
              have hn138t : NarrSlotAt t 138 ([merkleNodeOf ans0, merkleNodeOf ans1, merkleNodeOf ans2, merkleNodeOf ans3].getD ((u0 / 2) ^^^ 1) 0) :=
                narrSlotAt_of_frame hn138 hmemA1_t (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | (left; omega) | (right; omega)) (by decide)
              have hn139t : NarrSlotAt t 139 ([merkleNodeOf ansB0, merkleNodeOf ansB1].getD ((u0 / 4) ^^^ 1) 0) :=
                narrSlotAt_of_frame hn139 (fun a ha => by rw [hmemSC a ha, huC2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemC1 a])
                  (fun r hr => by simp at hr; subst hr; right; decide) (by decide)
              have hstFin : Steps signImage uQ2 41 41 t :=
                Steps.of_eq ((((((hstLN2.trans hstA2).trans hjalA2).trans hstWN2).trans hstC).trans hjalSC).trans hstSC) rfl rfl
              refine (simRun_of_steps_val_post ((merkleNodeOf ansB0, merkleNodeOf ansB1),
                  [lvl0.getD (u0 ^^^ 1) 0,
                   [merkleNodeOf ans0, merkleNodeOf ans1, merkleNodeOf ans2, merkleNodeOf ans3].getD ((u0 / 2) ^^^ 1) 0,
                   [merkleNodeOf ansB0, merkleNodeOf ansB1].getD ((u0 / 4) ^^^ 1) 0]) hstFin
                ⟨htpc', (hregAll .x4 (by decide)).trans hx4, by simpa using htChild, rfl,
                 fun i => by
                   fin_cases i
                   · exact ⟨hn137t, (hlvl0 (u0 ^^^ 1) hu0xor).2⟩
                   · exact ⟨hn138t, by
                       rcases show (u0 / 2) ^^^ 1 = 0 ∨ (u0 / 2) ^^^ 1 = 1 ∨ (u0 / 2) ^^^ 1 = 2 ∨ (u0 / 2) ^^^ 1 = 3 by omega with h | h | h | h <;>
                         simp [h, inMerkle_merkleNodeOf]⟩
                   · exact ⟨hn139t, by
                       rcases show (u0 / 4) ^^^ 1 = 0 ∨ (u0 / 4) ^^^ 1 = 1 by omega with h | h <;>
                         simp [h, inMerkle_merkleNodeOf]⟩,
                 hregAll, hmemAll⟩).conseq (by decide) fun _ _ _ ⟨hp, hst, hcyc, hblk, hcal⟩ _ =>
                   ⟨hp, by omega, by omega, hblk, hcal⟩).conseq
              (by decide) fun _ _ _ ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩).conseq
            (by decide) fun _ _ _ ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩).conseq
          (by decide) fun _ _ _ ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩).conseq
        (by decide) fun _ _ _ ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩).conseq
      (by decide) fun _ _ _ ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩
  exact hres.conseq
    (by decide) fun _ _ _ ⟨hp, hst, hcyc, hblk, hcal⟩ _ => ⟨hp, by omega, by omega, by omega, by omega⟩

/-! ============================================================================
    SECTION 4: Top-Level `ftsSignAll_spec` (`0x1afc#64`, `808,846` blocks)
    ============================================================================ -/

private theorem bv_sp_neg96_toNat (sp : Word) (hspLo : 0x10000 + 256 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO) :
    (sp + 18446744073709551520#64).toNat = sp.toNat - 96 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hc : (18446744073709551520#64 : Word).toNat = 18446744073709551520 := rfl
  rw [BitVec.toNat_add, hc, h64]
  have h1 : sp.toNat + 18446744073709551520 = (sp.toNat - 96) + 18446744073709551616 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]

private theorem bv_sp_off96_eq (sp : Word) (b c : Nat) (h : (18446744073709551520 + b) % 2 ^ 64 = c % 2 ^ 64) :
    sp + BitVec.ofNat 64 c = (sp + 18446744073709551520#64) + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, h]

private theorem bv_spT_add96_eq (sp : Word) :
    (sp + 18446744073709551520#64) + 96#64 = sp := by
  rw [BitVec.add_assoc]
  have hz : (18446744073709551520#64 : Word) + 96#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hc1 : (18446744073709551520#64 : Word).toNat = 18446744073709551520 := rfl
    have hc2 : (96#64 : Word).toNat = 96 := rfl
    have hc0 : (0#64 : Word).toNat = 0 := rfl
    rw [BitVec.toNat_add, hc1, hc2, hc0, h64]
  rw [hz, BitVec.add_zero]

private theorem bv_spT_off_valid (spT : Word) (off : Nat)
    (hspHi : spT.toNat + 96 ≤ RODATA_LO) (hspAl : spT.toNat % 8 = 0)
    (hoff : off ≤ 88) (hoal : off % 8 = 0) :
    accessValid (spT + BitVec.ofNat 64 off) 8 = true := by
  have ha : (spT + BitVec.ofNat 64 off).toNat = spT.toNat + off := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
  refine accessValid_of_nat _ 8 ?_ ?_
  · rw [ha]; unfold RODATA_LO MEMORY_BYTES at *; omega
  · rw [ha]; omega

theorem ftsSignAll_spec
    (skSeed : BitVec 128) (pos path53 : Nat)
    (midRanks : Fin R_MID → Fin N_MID) (termRank : Fin N_TERM)
    (sp : Word) (hsp : 0x10000 + 256 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = SG_PC_fts_sign_all)
    (hxs2 : s.getReg .x2 = sp) (hro : RoDataAt s) (hsk : SkSeedAt s skSeed)
    (hdig : DigFtsAt s pos path53) (hrk : FtsRanksAt s midRanks termRank) :
    SimRun signImage s (ftsSignLocal skSeed pos path53 midRanks termRank) FTS_SIGN_MAX_STEPS
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        ChildAt t res.1.1 res.1.2 ∧
        NarrAt t 4 res.2.1 ∧
        res.2.2.1.length = 50 ∧ (∀ i : Fin 50, NarrAt t (5 + i.val) (res.2.2.1.getD i.val 0)) ∧
        res.2.2.2.length = 3 ∧ (∀ i : Fin 3, NarrAt t (137 + i.val) (res.2.2.2.getD i.val 0)) ∧
        (InStep1 res.2.1 ∧ (∀ i : Fin 50, InChain (res.2.2.1.getD i.val 0)) ∧ (∀ i : Fin 3, InMerkle (res.2.2.2.getD i.val 0))) ∧
        RegsPreserved ftsSignClob s t ∧
        MemEqOutside (ftsSignMemRanges sp) s t ∧
        c.steps ≤ FTS_SIGN_MAX_STEPS ∧
        c.cycles ≤ 155000000 ∧
        c.blocks = FTS_SIGN_BLOCKS) := by
  obtain ⟨hspLo, hspHi, hspAl⟩ := hsp
  obtain ⟨hpos, hpath, hdigPos, hdigPath⟩ := hdig
  set spT : Word := sp + 18446744073709551520#64 with hspTDef
  have hspT_toNat : spT.toNat = sp.toNat - 96 := bv_sp_neg96_toNat sp hspLo hspHi
  have hspT_add96 : spT + 96#64 = sp := bv_spT_add96_eq sp
  have hspTLo : 0x10000 + 96 ≤ spT.toNat := by omega
  have hspTHi : spT.toNat + 96 ≤ RODATA_LO := by omega
  have hspTAl : spT.toNat % 8 = 0 := by omega
  have hsp0  : sp + 18446744073709551520#64 = spT := rfl
  have hsp8  : sp + 18446744073709551528#64 = spT + 8#64  := bv_sp_off96_eq sp 8  18446744073709551528 (by norm_num)
  have hsp16 : sp + 18446744073709551536#64 = spT + 16#64 := bv_sp_off96_eq sp 16 18446744073709551536 (by norm_num)
  have hsp24 : sp + 18446744073709551544#64 = spT + 24#64 := bv_sp_off96_eq sp 24 18446744073709551544 (by norm_num)
  have hsp32 : sp + 18446744073709551552#64 = spT + 32#64 := bv_sp_off96_eq sp 32 18446744073709551552 (by norm_num)
  have hsp40 : sp + 18446744073709551560#64 = spT + 40#64 := bv_sp_off96_eq sp 40 18446744073709551560 (by norm_num)
  have hsp48 : sp + 18446744073709551568#64 = spT + 48#64 := bv_sp_off96_eq sp 48 18446744073709551568 (by norm_num)
  have hsp56 : sp + 18446744073709551576#64 = spT + 56#64 := bv_sp_off96_eq sp 56 18446744073709551576 (by norm_num)
  have hsp64 : sp + 18446744073709551584#64 = spT + 64#64 := bv_sp_off96_eq sp 64 18446744073709551584 (by norm_num)
  have hsp72 : sp + 18446744073709551592#64 = spT + 72#64 := bv_sp_off96_eq sp 72 18446744073709551592 (by norm_num)
  have hsp80 : sp + 18446744073709551600#64 = spT + 80#64 := bv_sp_off96_eq sp 80 18446744073709551600 (by norm_num)
  have hsp88 : sp + 18446744073709551608#64 = spT + 88#64 := bv_sp_off96_eq sp 88 18446744073709551608 (by norm_num)
  -- 1. Prologue (`fsSymPro1a` 13 + `fsSymPro1b` 13 + `fsSymPro2a` 4 + `of_lwu` 1 + `fsSymPro2b` 1 = 32 steps)
  have hsubP1a : CodeAt signImage 0x1afc#64 fsBlkPro1a := pro_code_sub (lo := 0) (len := 13) (by decide)
  have hoblP1a : fsSymPro1a.res.obligs s := by
    have hv : ∀ off ≤ 88, off % 8 = 0 → accessValid (spT + BitVec.ofNat 64 off) 8 = true :=
      fun off hoff hoal => bv_spT_off_valid spT off hspTHi hspTAl hoff hoal
    simp only [Result.obligs, fsSymPro1a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hxs2,
      hsp0, hsp8, hsp16, hsp24, hsp32, hsp40, hsp48, hsp56, hsp64, hsp72, hsp80, hsp88,
      show accessValid spT 8 = true from by simpa [BitVec.add_zero] using hv 0 (by decide) (by decide),
      hv 8 (by decide) (by decide), hv 16 (by decide) (by decide), hv 24 (by decide) (by decide),
      hv 32 (by decide) (by decide), hv 40 (by decide) (by decide), hv 48 (by decide) (by decide),
      hv 56 (by decide) (by decide), hv 64 (by decide) (by decide), hv 72 (by decide) (by decide),
      hv 80 (by decide) (by decide), hv 88 (by decide) (by decide), and_true]
  have hstP1a : Steps signImage s 13 13 (fsSymPro1a.res.st.toState s (fsSymPro1a.res.pc.eval s)) :=
    Steps.of_eq (symRun_sound fsSymPro1a hsubP1a s hpc hoblP1a) rfl rfl
  set uP1a := fsSymPro1a.res.st.toState s (fsSymPro1a.res.pc.eval s) with huP1a
  have huP1apc : uP1a.pc = 0x1b30#64 := by simp only [huP1a, SymState.toState_pc, fsSymPro1a.res, E.eval]
  have hregP1a : RegsPreserved [.x2] s uP1a := SymState.regsPreserved fsPresPro1a s _
  have hmemP1a : MemEqOutside [(spT.toNat, spT.toNat + 96)] s uP1a :=
    SymState.memEqOutside _ _ (by
      intro kv hkv addr had
      have hdisj := had (spT.toNat, spT.toNat + 96) List.mem_cons_self
      simp only [fsSymPro1a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval, E.eval, hxs2, hsp0, hsp8, hsp16, hsp24, hsp32, hsp40, hsp48, hsp56, hsp64, hsp72, hsp80, hsp88]
         intro heq; have h := congrArg BitVec.toNat heq
         try (rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at h)
         omega))
  have hsubP1b : CodeAt signImage 0x1b30#64 fsBlkPro1b := pro_code_sub (lo := 13) (len := 13) (by decide)
  have hoblP1b : fsSymPro1b.res.obligs uP1a := by
    simp only [Result.obligs, fsSymPro1b.res, Oblig.all]
  have hstP1b : Steps signImage uP1a 13 13 (fsSymPro1b.res.st.toState uP1a (fsSymPro1b.res.pc.eval uP1a)) :=
    Steps.of_eq (symRun_sound fsSymPro1b hsubP1b uP1a huP1apc hoblP1b) rfl rfl
  set uP1 := fsSymPro1b.res.st.toState uP1a (fsSymPro1b.res.pc.eval uP1a) with huP1
  have huP1pc : uP1.pc = 0x1b64#64 := by simp only [huP1, SymState.toState_pc, fsSymPro1b.res, E.eval]
  have hregP1b : RegsPreserved [.x4, .x5, .x8, .x9, .x23] uP1a uP1 := SymState.regsPreserved fsPresPro1b uP1a _
  have hmemP1b : ∀ a, uP1.getMem a = uP1a.getMem a := SymState.memEq_of_nil fsNilPro1b uP1a _
  have hregP1 : RegsPreserved [.x2, .x4, .x5, .x8, .x9, .x23] s uP1 :=
    hregP1a.trans hregP1b (by decide) (by decide)
  have hmemP1 : MemEqOutside [(spT.toNat, spT.toNat + 96)] s uP1 :=
    fun a ha => (hmemP1b a).trans (hmemP1a a ha)
  have hspNe : ∀ a b : Nat, a ≤ 88 → b ≤ 88 → a ≠ b → spT + BitVec.ofNat 64 a ≠ spT + BitVec.ofNat 64 b := fun a b ha hb hab h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, hspT_toNat, BitVec.toNat_add, hspT_toNat,
      bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)] at this; omega
  have huP1a_dig0 : uP1a.getMem ADDR_DIG = s.getMem ADDR_DIG :=
    hmemP1a _ (fun r hr => by simp at hr; subst hr; left; have : ADDR_DIG.toNat = 0x1240 := rfl; omega)
  have huP1a_dig8 : uP1a.getMem (ADDR_DIG + 8#64) = s.getMem (ADDR_DIG + 8#64) :=
    hmemP1a _ (fun r hr => by simp at hr; subst hr; left; have : (ADDR_DIG + 8#64).toNat = 0x1248 := rfl; omega)
  have huP1a_rk16 : uP1a.getMem (ADDR_RANKS + 16#64) = s.getMem (ADDR_RANKS + 16#64) :=
    hmemP1a _ (fun r hr => by simp at hr; subst hr; left; have : (ADDR_RANKS + 16#64).toNat = 0x1290 := rfl; omega)
  have huP1_5 : uP1.getReg .x5 = BitVec.ofNat 64 termRank.val := by
    have htrLt : termRank.val < N_TERM := termRank.isLt
    have hbyte : uP1a.getByte (ADDR_RANKS + 16#64) = BitVec.ofNat 8 termRank.val := by
      unfold MachineState.getByte
      rw [show alignToDword (ADDR_RANKS + 16#64) = ADDR_RANKS + 16#64 from by decide, huP1a_rk16]
      exact hrk.2
    simp only [huP1, SymState.toState_getReg, fsSymPro1b.res, RegFile.get, E.eval]
    change (uP1a.getByte (ADDR_RANKS + 16#64)).zeroExtend 64 = BitVec.ofNat 64 termRank.val
    rw [hbyte]; apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.ofNat 8 termRank.val)).toNat = (BitVec.ofNat 64 termRank.val).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold N_TERM at htrLt; omega), Nat.mod_eq_of_lt (by unfold N_TERM at htrLt; omega),
      Nat.mod_eq_of_lt (by unfold N_TERM at htrLt; omega)]
  have hroP1 : RoDataAt uP1 := fun off hoff => by
    unfold MachineState.getByte
    have h1 : (alignToDword (RODATA_BASE + BitVec.ofNat 64 off)).toNat ≥ RODATA_LO := by
      rw [alignToDword_toNat, roData_addr_toNat off hoff]; unfold RODATA_LO; omega
    rw [hmemP1 _ (fun r hr => by simp at hr; subst hr; right; omega)]; exact hro off hoff
  have htrAddr : (BitVec.ofNat 64 termRank.val <<< 2) + 0xfffe10#64 = RODATA_BASE + BitVec.ofNat 64 (160 + 4 * termRank.val) := by
    have htrLt : termRank.val < N_TERM := termRank.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      show (0xfffe10#64 : Word).toNat = RODATA_LO + 160 from rfl, Nat.shiftLeft_eq,
      roData_addr_toNat (160 + 4 * termRank.val) (by unfold RODATA_LEN N_TERM at *; omega)]
    unfold RODATA_LO N_TERM at *; omega
  have hsubP2a : CodeAt signImage 0x1b64#64 fsBlkPro2a := pro_code_sub (lo := 26) (len := 4) (by decide)
  have hstP2a : Steps signImage uP1 4 4 (fsSymPro2a.res.st.toState uP1 (fsSymPro2a.res.pc.eval uP1)) :=
    Steps.of_eq (symRun_sound fsSymPro2a hsubP2a uP1 huP1pc trivial) rfl rfl
  set uP2a := fsSymPro2a.res.st.toState uP1 (fsSymPro2a.res.pc.eval uP1) with huP2a
  have huP2apc : uP2a.pc = 0x1b74#64 := by simp only [huP2a, SymState.toState_pc, fsSymPro2a.res, E.eval]
  have hregP2a : RegsPreserved [.x5, .x6] uP1 uP2a := SymState.regsPreserved fsPresPro2a uP1 _
  have hmemP2a : ∀ a, uP2a.getMem a = uP1.getMem a := SymState.memEq_of_nil fsNilPro2a uP1 _
  have huP2a_5 : uP2a.getReg .x5 = RODATA_BASE + BitVec.ofNat 64 (160 + 4 * termRank.val) := by
    simp only [huP2a, SymState.toState_getReg, fsSymPro2a.res, RegFile.get, E.eval, BinOp.eval,
      huP1_5, show (2#64 : Word).toNat % 64 = 2 from rfl, htrAddr]
  have hfLwu : fetch signImage uP2a = some (.base (.LWU .x18 .x5 0#12)) := by
    have hsub := pro_code_sub (lo := 30) (len := 1) (by decide)
    rw [CodeAt.fetch_at hsub 0 0x0002e903#32 rfl uP2a (by simpa [BitVec.add_zero] using huP2apc)]; rfl
  have hvLwu : accessValid (uP2a.getReg .x5 + signExtend12 0#12) 4 = true := by
    have htrLt : termRank.val < N_TERM := termRank.isLt
    rw [huP2a_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hto := roData_addr_toNat (160 + 4 * termRank.val) (by unfold RODATA_LEN N_TERM at *; omega)
    exact accessValid_of_nat _ 4 (by rw [hto]; unfold RODATA_LO N_TERM MEMORY_BYTES at *; omega) (by rw [hto]; unfold RODATA_LO; omega)
  set uP2b := (uP2a.setReg .x18 ((uP2a.getWord32 (uP2a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (uP2a.pc + 4#64) with huP2b
  have hstLwu : Steps signImage uP2a 1 1 uP2b := Steps.of_lwu hfLwu hvLwu
  have huP2bpc : uP2b.pc = 0x1b78#64 := by rw [huP2b]; change uP2a.pc + 4#64 = 0x1b78#64; rw [huP2apc]; decide
  have hregLwu : RegsPreserved [.x18] uP2a uP2b := fun r hr => by
    rw [huP2b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; exact hr (by simp [h]))]
  have hmemLwu : ∀ a, uP2b.getMem a = uP2a.getMem a := fun a => by
    rw [huP2b, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsubP2b : CodeAt signImage 0x1b78#64 fsBlkPro2b := pro_code_sub (lo := 31) (len := 1) (by decide)
  have hstP2b : Steps signImage uP2b 1 1 (fsSymPro2b.res.st.toState uP2b (fsSymPro2b.res.pc.eval uP2b)) :=
    Steps.of_eq (symRun_sound fsSymPro2b hsubP2b uP2b huP2bpc trivial) rfl rfl
  set u0 := fsSymPro2b.res.st.toState uP2b (fsSymPro2b.res.pc.eval uP2b) with hu0
  have hregP2b : RegsPreserved [.x19] uP2b u0 := SymState.regsPreserved fsPresPro2b uP2b _
  have hmemP2b : ∀ a, u0.getMem a = uP2b.getMem a := SymState.memEq_of_nil fsNilPro2b uP2b _
  have hregLwu2b : RegsPreserved [.x18, .x19] uP2a u0 :=
    hregLwu.trans hregP2b (by decide) (by decide)
  have hregP2 : RegsPreserved [.x5, .x6, .x18, .x19] uP1 u0 :=
    hregP2a.trans hregLwu2b (by decide) (by decide)
  have hmemP2 : ∀ a, u0.getMem a = uP1.getMem a := fun a => (hmemP2b a).trans ((hmemLwu a).trans (hmemP2a a))
  have hstPro : Steps signImage s 32 32 u0 :=
    Steps.of_eq ((((hstP1a.trans hstP1b).trans hstP2a).trans hstLwu).trans hstP2b) rfl rfl
  -- Verify saved regs on stack at `u0`
  have hsaved0 : ∀ (off : Nat) (r : Reg), (off, r) ∈
      [(0, .x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20),
       (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25), (88, .x26)] →
      u0.getMem (spT + BitVec.ofNat 64 off) = s.getReg r := by
    intro off r hmem
    rw [hmemP2, hmemP1b]
    have hstep : ∀ (a : Word), uP1a.getMem a =
        if a = spT + 88#64 then s.getReg .x26
        else if a = spT + 80#64 then s.getReg .x25
        else if a = spT + 72#64 then s.getReg .x24
        else if a = spT + 64#64 then s.getReg .x23
        else if a = spT + 56#64 then s.getReg .x22
        else if a = spT + 48#64 then s.getReg .x21
        else if a = spT + 40#64 then s.getReg .x20
        else if a = spT + 32#64 then s.getReg .x19
        else if a = spT + 24#64 then s.getReg .x18
        else if a = spT + 16#64 then s.getReg .x9
        else if a = spT + 8#64  then s.getReg .x8
        else if a = spT         then s.getReg .x1
        else s.getMem a := fun a => by
      rw [huP1a, SymState.toState_getMem, fsSymPro1a.res]
      change (if a = s.getReg .x2 + 18446744073709551608#64 then s.getReg .x26
        else if a = s.getReg .x2 + 18446744073709551600#64 then s.getReg .x25
        else if a = s.getReg .x2 + 18446744073709551592#64 then s.getReg .x24
        else if a = s.getReg .x2 + 18446744073709551584#64 then s.getReg .x23
        else if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x22
        else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x21
        else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x20
        else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x19
        else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x18
        else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x9
        else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x8
        else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x1
        else s.getMem a) = _
      rw [hxs2, hsp88, hsp80, hsp72, hsp64, hsp56, hsp48, hsp40, hsp32, hsp24, hsp16, hsp8, hsp0]
    rw [hstep]
    have hne0 : ∀ b ≤ 88, b ≠ 0 → spT ≠ spT + BitVec.ofNat 64 b := fun b hb hne => by
      simpa [BitVec.add_zero] using hspNe 0 b (by decide) hb hne.symm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                     ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [BitVec.add_zero]
      rw [if_neg (hne0 88 (by decide) (by decide)), if_neg (hne0 80 (by decide) (by decide)),
          if_neg (hne0 72 (by decide) (by decide)), if_neg (hne0 64 (by decide) (by decide)),
          if_neg (hne0 56 (by decide) (by decide)), if_neg (hne0 48 (by decide) (by decide)),
          if_neg (hne0 40 (by decide) (by decide)), if_neg (hne0 32 (by decide) (by decide)),
          if_neg (hne0 24 (by decide) (by decide)), if_neg (hne0 16 (by decide) (by decide)),
          if_neg (hne0 8  (by decide) (by decide)), if_pos rfl]
    · rw [if_neg (hspNe 8 88 (by decide) (by decide) (by decide)), if_neg (hspNe 8 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 8 72 (by decide) (by decide) (by decide)), if_neg (hspNe 8 64 (by decide) (by decide) (by decide)),
          if_neg (hspNe 8 56 (by decide) (by decide) (by decide)), if_neg (hspNe 8 48 (by decide) (by decide) (by decide)),
          if_neg (hspNe 8 40 (by decide) (by decide) (by decide)), if_neg (hspNe 8 32 (by decide) (by decide) (by decide)),
          if_neg (hspNe 8 24 (by decide) (by decide) (by decide)), if_neg (hspNe 8 16 (by decide) (by decide) (by decide)),
          if_pos rfl]
    · rw [if_neg (hspNe 16 88 (by decide) (by decide) (by decide)), if_neg (hspNe 16 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 16 72 (by decide) (by decide) (by decide)), if_neg (hspNe 16 64 (by decide) (by decide) (by decide)),
          if_neg (hspNe 16 56 (by decide) (by decide) (by decide)), if_neg (hspNe 16 48 (by decide) (by decide) (by decide)),
          if_neg (hspNe 16 40 (by decide) (by decide) (by decide)), if_neg (hspNe 16 32 (by decide) (by decide) (by decide)),
          if_neg (hspNe 16 24 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [if_neg (hspNe 24 88 (by decide) (by decide) (by decide)), if_neg (hspNe 24 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 24 72 (by decide) (by decide) (by decide)), if_neg (hspNe 24 64 (by decide) (by decide) (by decide)),
          if_neg (hspNe 24 56 (by decide) (by decide) (by decide)), if_neg (hspNe 24 48 (by decide) (by decide) (by decide)),
          if_neg (hspNe 24 40 (by decide) (by decide) (by decide)), if_neg (hspNe 24 32 (by decide) (by decide) (by decide)),
          if_pos rfl]
    · rw [if_neg (hspNe 32 88 (by decide) (by decide) (by decide)), if_neg (hspNe 32 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 32 72 (by decide) (by decide) (by decide)), if_neg (hspNe 32 64 (by decide) (by decide) (by decide)),
          if_neg (hspNe 32 56 (by decide) (by decide) (by decide)), if_neg (hspNe 32 48 (by decide) (by decide) (by decide)),
          if_neg (hspNe 32 40 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [if_neg (hspNe 40 88 (by decide) (by decide) (by decide)), if_neg (hspNe 40 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 40 72 (by decide) (by decide) (by decide)), if_neg (hspNe 40 64 (by decide) (by decide) (by decide)),
          if_neg (hspNe 40 56 (by decide) (by decide) (by decide)), if_neg (hspNe 40 48 (by decide) (by decide) (by decide)),
          if_pos rfl]
    · rw [if_neg (hspNe 48 88 (by decide) (by decide) (by decide)), if_neg (hspNe 48 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 48 72 (by decide) (by decide) (by decide)), if_neg (hspNe 48 64 (by decide) (by decide) (by decide)),
          if_neg (hspNe 48 56 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [if_neg (hspNe 56 88 (by decide) (by decide) (by decide)), if_neg (hspNe 56 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 56 72 (by decide) (by decide) (by decide)), if_neg (hspNe 56 64 (by decide) (by decide) (by decide)),
          if_pos rfl]
    · rw [if_neg (hspNe 64 88 (by decide) (by decide) (by decide)), if_neg (hspNe 64 80 (by decide) (by decide) (by decide)),
          if_neg (hspNe 64 72 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [if_neg (hspNe 72 88 (by decide) (by decide) (by decide)), if_neg (hspNe 72 80 (by decide) (by decide) (by decide)),
          if_pos rfl]
    · rw [if_neg (hspNe 80 88 (by decide) (by decide) (by decide)), if_pos rfl]
    · exact if_pos rfl
  -- Verify entry regs to `ftsTermRow_spec`
  have hu0_pc : u0.pc = 0x1b7c#64 := by simp only [hu0, SymState.toState_pc, fsSymPro2b.res, E.eval]
  have hu0_2  : u0.getReg .x2 = spT :=
    (hregP2 .x2 (by decide)).trans ((hregP1b .x2 (by decide)).trans
      (by simp only [huP1a, SymState.toState_getReg, fsSymPro1a.res, RegFile.get, E.eval, BinOp.eval, hxs2, hsp0]))
  have hu0_4  : u0.getReg .x4 = BitVec.ofNat 64 pos := by
    rw [hregP2 .x4 (by decide)]
    simp only [huP1, SymState.toState_getReg, fsSymPro1b.res, RegFile.get, E.eval, BinOp.eval,
      show (0x1240#64 : Word) = ADDR_DIG from rfl, show (27#64 : Word).toNat % 64 = 27 from rfl,
      huP1a_dig0, hdigPos]
  have hu0_8 : u0.getReg .x8 = BitVec.ofNat 64 (path53 % 4) := by
    rw [hregP2 .x8 (by decide)]
    simp only [huP1, SymState.toState_getReg, fsSymPro1b.res, RegFile.get, E.eval, BinOp.eval,
      show (0x1248#64 : Word) = ADDR_DIG + 8#64 from rfl, show (11#64 : Word).toNat % 64 = 11 from rfl,
      huP1a_dig8, hdigPath]
    exact bv_and_mask_ofNat (by omega) (k := 2) (mask := 3#64) (by decide) (by decide)
  have hu0_23 : u0.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := by
    rw [hregP2 .x23 (by decide)]
    simp only [huP1, SymState.toState_getReg, fsSymPro1b.res, RegFile.get, E.eval, BinOp.eval,
      show (0x1248#64 : Word) = ADDR_DIG + 8#64 from rfl,
      show (11#64 : Word).toNat % 64 = 11 from rfl, show (2#64 : Word).toNat % 64 = 2 from rfl,
      huP1a_dig8, hdigPath, bv_shr_ofNat (by omega : path53 < 2 ^ 64)]; rfl
  have hu0_9 : u0.getReg .x9 = BitVec.ofNat 64 ((path53 / 4) % W_FULL) := by
    rw [hregP2 .x9 (by decide)]
    simp only [huP1, SymState.toState_getReg, fsSymPro1b.res, RegFile.get, E.eval, BinOp.eval,
      show (0x1248#64 : Word) = ADDR_DIG + 8#64 from rfl,
      show (11#64 : Word).toNat % 64 = 11 from rfl, show (2#64 : Word).toNat % 64 = 2 from rfl,
      huP1a_dig8, hdigPath, bv_shr_ofNat (by omega : path53 < 2 ^ 64)]
    have h := bv_and_mask_ofNat (x := path53 / 4) (k := 9) (by omega) (mask := 0x1ff#64) (by decide) (by decide)
    simpa [W_FULL] using h
  have hu0_18 : u0.getReg .x18 = (packCw3 (decodeTermCw termRank)).zeroExtend 64 := by
    have htrLt : termRank.val < N_TERM := termRank.isLt
    have hroP2a : RoDataAt uP2a := fun off hoff => by
      unfold MachineState.getByte; rw [hmemP2a]; exact hroP1 off hoff
    have hroW := roData_getWord32 hroP2a (160 + 4 * termRank.val) (by omega) (by unfold RODATA_LEN N_TERM at *; omega)
    rw [roU32_cbTerm termRank] at hroW
    rw [hregP2b .x18 (by decide), huP2b, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      huP2a_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact congrArg (BitVec.zeroExtend 64) hroW
  have hu0_19 : u0.getReg .x19 = 0#64 := by simp only [hu0, SymState.toState_getReg, fsSymPro2b.res, RegFile.get, E.eval]
  have hsk0 : SkSeedAt u0 skSeed :=
    ⟨by rw [hmemP2, hmemP1 _ (fun r hr => by simp at hr; subst hr; have : ADDR_SK_SEED.toNat < 0x10000 := (by decide); left; omega)]; exact hsk.1,
     by rw [hmemP2, hmemP1 _ (fun r hr => by simp at hr; subst hr; have : (ADDR_SK_SEED + 8#64).toNat < 0x10000 := (by decide); left; omega)]; exact hsk.2⟩
  -- 2. Terminal row (`ftsTermRow_spec`)
  have hTerm := simRun_steps_then_cost hstPro
    (ftsTermRow_spec skSeed pos ((path53 / 4) % W_FULL) (path53 % 4) termRank hpos
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) spT (by omega) (by omega) hspTAl
      u0 hu0_pc hu0_2 hu0_4 hu0_8 hu0_9 hu0_18 hu0_19 hsk0)
  -- 3. Bind Terminal -> Middle (`ftsMidRows_spec`) -> Upper (`ftsUpperSign_spec`) -> Epilogue
  have hSign : SimRun signImage s (ftsSignLocal skSeed pos path53 midRanks termRank)
      ((32 + 1894912) + (32283666 + (460 + 14)))
      (fun t (res : (Node × Node) × Node × List Node × List Node) c =>
        (t.pc = s.getReg .x1 &&& ~~~1#64 ∧
         t.getReg .x4 = BitVec.ofNat 64 pos ∧
         ChildAt t res.1.1 res.1.2 ∧
         NarrAt t 4 res.2.1 ∧
         res.2.2.1.length = 50 ∧ (∀ i : Fin 50, NarrAt t (5 + i.val) (res.2.2.1.getD i.val 0)) ∧
         res.2.2.2.length = 3 ∧ (∀ i : Fin 3, NarrAt t (137 + i.val) (res.2.2.2.getD i.val 0)) ∧
         (InStep1 res.2.1 ∧ (∀ i : Fin 50, InChain (res.2.2.1.getD i.val 0)) ∧ (∀ i : Fin 3, InMerkle (res.2.2.2.getD i.val 0))) ∧
         RegsPreserved ftsSignClob s t ∧
         MemEqOutside (ftsSignMemRanges sp) s t) ∧
        c.steps ≤ (32 + 1894912) + (32283666 + (460 + 14)) ∧
        c.cycles ≤ (32 + (2008576 + 48640 * ORACLE_QUERY_RISCV_CYCLES)) +
          ((33804066 + 760200 * ORACLE_QUERY_RISCV_CYCLES) + ((480 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 14)) ∧
        c.blocks = 48640 + (760200 + 6) ∧
        c.calls = 48640 + (760200 + 6)) := by
    unfold ftsSignLocal; dsimp only
    refine simRun_bind_cost hTerm
      (m₂ := 32283666 + (460 + 14))
      (y₂ := (33804066 + 760200 * ORACLE_QUERY_RISCV_CYCLES) + ((480 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 14))
      (b₂ := 760200 + 6) (k₂ := 760200 + 6)
      fun u1 ⟨rnext, nTermL, nTerm1, nTerm0⟩ ⟨hu1pc, hu1_2, hu1_4, hregT, hrLen, hrSlots,
          hnTermLS1, hnTerm1Ch, hnTerm0Ch, hn4, hn5, hn6, hmemT⟩ => by
      have hu1_23 : u1.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := (hregT .x23 (by decide)).trans hu0_23
      have hro1 : RoDataAt u1 := fun off hoff => by
        unfold MachineState.getByte
        have h1 : (alignToDword (RODATA_BASE + BitVec.ofNat 64 off)).toNat ≥ RODATA_LO := by
          rw [alignToDword_toNat, roData_addr_toNat off hoff]; unfold RODATA_LO; omega
        rw [hmemT _ (fun r hr => by simp only [tmMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold RODATA_LO at * <;> omega), hmemP2 _]
        exact hroP1 off hoff
      have hmidRk1 : ∀ r : Fin R_MID, u1.getByte (ADDR_RANKS + BitVec.ofNat 64 r.val) = BitVec.ofNat 8 (midRanks r).val := fun r => by
        unfold MachineState.getByte
        have hlt : r.val < 16 := r.isLt
        have h1 : (ADDR_RANKS + BitVec.ofNat 64 r.val).toNat = 0x1280 + r.val := by
          rw [BitVec.toNat_add, show ADDR_RANKS.toNat = 0x1280 from rfl, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have ha : (alignToDword (ADDR_RANKS + BitVec.ofNat 64 r.val)).toNat = (0x1280 + r.val) / 8 * 8 := by
          rw [alignToDword_toNat, h1]; omega
        rw [hmemT _ (fun rng hr => by simp only [tmMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (left; omega) | (right; omega)),
          hmemP2 _, hmemP1 _ (fun rng hr => by simp at hr; subst hr; left; omega)]
        exact hrk.1 r
      have hMid := ftsMidRows_spec pos path53 midRanks rnext hpos hpath hrLen spT hspTLo (by omega) hspTAl
        u1 hu1pc hu1_2 hu1_4 hu1_23 hro1 hmidRk1 hrSlots
      refine simRun_bind_cost hMid (m₂ := 460 + 14) (y₂ := (480 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 14) (b₂ := 6) (k₂ := 6)
        fun u2 ⟨top8, midNodes⟩ ⟨hu2pc, hu2_2, hu2_4, hu2_23, hregM, htop8Len, htop8, hmidLen, hmidN, hmemM⟩ => by
          have hu0Lt : path53 / 2 ^ 50 < 8 := by
            have : 2 ^ 53 = 8 * 2 ^ 50 := by decide
            rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
          have hUp := ftsUpperSign_spec pos (path53 / 2 ^ 50) top8 hpos hu0Lt htop8Len u2 hu2pc hu2_4 hu2_23 htop8
          -- Epilogue (`fsSymEpi`, 14 steps): restore saved regs + `sp`, return to `ra &&& ~~~1`
          have hsubE : CodeAt signImage 0x2504#64 fsBlkEpi := up_code_sub (lo := 63) (len := 14) (by decide)
          have hUpEpi := simRun_then_steps_cost hUp (k := 14) (cyc := 14)
            (f := fun u3 => fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3))
            (fun u3 _ ⟨hu3pc, _, _, _, _, hregU, _⟩ => by
              have hu3_2 : u3.getReg .x2 = spT := (hregU .x2 (by decide)).trans hu2_2
              have hoblE : fsSymEpi.res.obligs u3 := by
                have hv : ∀ off ≤ 88, off % 8 = 0 → accessValid (spT + BitVec.ofNat 64 off) 8 = true :=
                  fun off hoff hoal => bv_spT_off_valid spT off hspTHi hspTAl hoff hoal
                simp only [Result.obligs, fsSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_2, BitVec.add_zero]
                simp only [show accessValid spT 8 = true from by simpa [BitVec.add_zero] using hv 0 (by decide) (by decide),
                  hv 8 (by decide) (by decide), hv 16 (by decide) (by decide), hv 24 (by decide) (by decide),
                  hv 32 (by decide) (by decide), hv 40 (by decide) (by decide), hv 48 (by decide) (by decide),
                  hv 56 (by decide) (by decide), hv 64 (by decide) (by decide), hv 72 (by decide) (by decide),
                  hv 80 (by decide) (by decide), hv 88 (by decide) (by decide), true_and, and_true]
              exact Steps.of_eq (symRun_sound fsSymEpi hsubE u3 hu3pc hoblE) rfl rfl)
          have hUpEpi' : SimRun signImage u2 (Scheme.ftsUpperSignM pos (path53 / 2 ^ 50) top8) (460 + 14)
              (fun u a c =>
                (∃ u3, (u3.pc = 0x2504#64 ∧ u3.getReg .x4 = BitVec.ofNat 64 pos ∧ ChildAt u3 a.1.1 a.1.2 ∧
                  a.2.length = 3 ∧ (∀ i : Fin 3, NarrSlotAt u3 (137 + i.val) (a.2.getD i.val 0) ∧ InMerkle (a.2.getD i.val 0)) ∧
                  RegsPreserved fsUpClob u2 u3 ∧
                  MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1380, 0x13C0),
                    (0x3120, 0x3180), (0xC000, 0x10000)] u2 u3) ∧
                  u = fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3)) ∧
                c.steps ≤ 460 + 14 ∧ c.cycles ≤ (480 + 6 * ORACLE_QUERY_RISCV_CYCLES) + 14 ∧
                c.blocks = 6 ∧ c.calls = 6) :=
            hUpEpi.conseq (le_refl _) fun u a c ⟨u3, hp, heq, hst, hcyc, hblk, hcal⟩ _ =>
              ⟨⟨u3, hp, heq⟩, hst, hcyc, hblk, hcal⟩
          refine simRun_map_cost (f := fun (r : (Node × Node) × List Node) => (r.1, nTermL, [nTerm1, nTerm0] ++ midNodes, r.2)) hUpEpi' ?_
          exact fun t ⟨children, upperAuth⟩ ⟨u3, ⟨_, hu3_4, hu3ch, huaLen, huaN, hregU, hmemU⟩, htEq⟩ => by
              subst htEq
              have hu3_2 : u3.getReg .x2 = spT := (hregU .x2 (by decide)).trans hu2_2
              have hregE : RegsPreserved (.x2 :: fsSavedRegs) u3 (fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3)) :=
                SymState.regsPreserved fsPresEpi u3 _
              have hmemE : ∀ a, (fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3)).getMem a = u3.getMem a :=
                SymState.memEq_of_nil fsNilEpi u3 _
              -- Saved frame `[spT, spT + 96)` untouched across Term, Mid, and Upper!
              have hsaved3 : ∀ off ≤ 88, u3.getMem (spT + BitVec.ofNat 64 off) = u0.getMem (spT + BitVec.ofNat 64 off) := fun off hoff => by
                have ha : (spT + BitVec.ofNat 64 off).toNat = spT.toNat + off := by
                  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
                rw [hmemU _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
                    hmemM _ (fun r hr => by simp only [mdMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
                    hmemT _ (fun r hr => by simp only [tmMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
              have hregAll : RegsPreserved ftsSignClob s (fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3)) := by
                intro r hr
                by_cases hr2 : r = .x2
                · subst hr2; simp only [SymState.toState_getReg, fsSymEpi.res, RegFile.get, E.eval, BinOp.eval, hu3_2, hspT_add96, hxs2]
                · by_cases hrs : r ∈ fsSavedRegs
                  · simp only [fsSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hrs
                    rcases hrs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      (simp only [SymState.toState_getReg, fsSymEpi.res, RegFile.get, E.eval, BinOp.eval, hu3_2, BitVec.add_zero];
                       first
                       | (rw [show u3.getMem spT = u0.getMem spT from by simpa [BitVec.add_zero] using hsaved3 0 (by decide)];
                          simpa [BitVec.add_zero] using hsaved0 0 .x1 (by simp))
                       | (rw [hsaved3 _ (by decide)]; exact hsaved0 _ _ (by simp)))
                  · have hnot : r ∉ [.x2, .x4, .x5, .x8, .x9, .x23] ∧ r ∉ [.x5, .x6, .x18, .x19] ∧
                        r ∉ tmClob ∧ r ∉ mdRowClob ∧ r ∉ fsUpClob := by
                      revert hr hrs hr2; cases r <;> decide
                    rw [hregE r (by simp [hr2, hrs]), hregU r hnot.2.2.2.2, hregM r hnot.2.2.2.1,
                      hregT r hnot.2.2.1, hregP2 r hnot.2.1, hregP1 r hnot.1]
              have hmemAll : MemEqOutside (ftsSignMemRanges sp) s (fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3)) := by
                have mP1 : MemEqOutside (ftsSignMemRanges sp) s uP1 := MemEqOutside.mono hmemP1 fun r hr => by simp at hr; subst hr; exact ⟨(sp.toNat - 208, sp.toNat), by simp [ftsSignMemRanges], by omega, by omega⟩
                have mT : MemEqOutside (ftsSignMemRanges sp) u0 u1 := MemEqOutside.mono hmemT fun r hr => by
                  simp only [tmMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · exact ⟨(0x2080, 0x26E0), by simp [ftsSignMemRanges], by omega, by omega⟩
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · exact ⟨(sp.toNat - 208, sp.toNat), by simp [ftsSignMemRanges], by omega, by omega⟩
                have mM : MemEqOutside (ftsSignMemRanges sp) u1 u2 := MemEqOutside.mono hmemM fun r hr => by
                  simp only [mdMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · exact ⟨(0x2080, 0x26E0), by simp [ftsSignMemRanges], by omega, by omega⟩
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · exact ⟨(sp.toNat - 208, sp.toNat), by simp [ftsSignMemRanges], by omega, by omega⟩
                have mU : MemEqOutside (ftsSignMemRanges sp) u2 u3 := MemEqOutside.mono hmemU fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · refine ⟨(_, _), ?_, le_refl _, le_refl _⟩; simp [ftsSignMemRanges]
                  · exact ⟨(0x8000, 0x10000), by simp [ftsSignMemRanges], by omega, by omega⟩
                exact fun a ha => (hmemE a).trans ((mU a ha).trans ((mM a ha).trans ((mT a ha).trans ((hmemP2 a).trans (mP1 a ha)))))
              have hpcFin : (fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3)).pc = s.getReg .x1 &&& ~~~1#64 := by
                simp only [SymState.toState_pc, fsSymEpi.res, E.eval, BinOp.eval, hu3_2]
                rw [show u3.getMem spT = u0.getMem spT from by simpa [BitVec.add_zero] using hsaved3 0 (by decide),
                  show u0.getMem spT = s.getReg .x1 from by simpa [BitVec.add_zero] using hsaved0 0 .x1 (by simp)]; rfl
              have hnTermPres : ∀ sl (x : Node), (sl = 4 ∨ sl = 5 ∨ sl = 6) → NarrSlotAt u1 sl x →
                  NarrAt (fsSymEpi.res.st.toState u3 (fsSymEpi.res.pc.eval u3)) sl x := fun sl x hsl hns => by
                have h2 : NarrSlotAt u2 sl x := narrSlotAt_of_frame hns hmemM
                  (fun r hr => by simp only [mdMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hsl with rfl | rfl | rfl <;> first | (left; omega) | (right; omega)) (by rcases hsl with rfl | rfl | rfl <;> decide)
                have h3 : NarrSlotAt u3 sl x := narrSlotAt_of_frame h2 hmemU
                  (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rcases hsl with rfl | rfl | rfl <;> first | (left; omega) | (right; omega)) (by rcases hsl with rfl | rfl | rfl <;> decide)
                exact narrAt_of_narrSlotAt (narrSlotAt_of_frame (rs := []) h3 (fun a _ => hmemE a) (fun _ h => by cases h) (by rcases hsl with rfl | rfl | rfl <;> decide))
              refine ⟨hpcFin, (hregE .x4 (by decide)).trans hu3_4,
                ⟨⟨(hmemE _).trans hu3ch.1.1, (hmemE _).trans hu3ch.1.2.1, (hmemE _).trans hu3ch.1.2.2⟩,
                 ⟨(hmemE _).trans hu3ch.2.1, (hmemE _).trans hu3ch.2.2.1, (hmemE _).trans hu3ch.2.2.2⟩⟩,
                hnTermPres 4 nTermL (Or.inl rfl) hn4,
                by simp [hmidLen],
                fun i => by
                  by_cases hi0 : i.val = 0
                  · rw [hi0]; exact hnTermPres 5 nTerm1 (Or.inr (Or.inl rfl)) hn5
                  · by_cases hi1 : i.val = 1
                    · rw [hi1]; exact hnTermPres 6 nTerm0 (Or.inr (Or.inr rfl)) hn6
                    · have hget : ([nTerm1, nTerm0] ++ midNodes).getD i.val 0 = midNodes.getD (i.val - 2) 0 := by
                        rcases hk : i.val with _ | _ | k
                        · exact absurd hk hi0
                        · exact absurd hk hi1
                        · rfl
                      rw [hget]
                      have hm3 : NarrSlotAt u3 (5 + i.val) (midNodes.getD (i.val - 2) 0) :=
                        narrSlotAt_of_frame (by simpa [show 7 + (i.val - 2) = 5 + i.val by omega] using (hmidN (i.val - 2) (by omega)).1) hmemU
                          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | (left; omega) | (right; omega)) (by omega)
                      exact narrAt_of_narrSlotAt (narrSlotAt_of_frame (rs := []) hm3 (fun a _ => hmemE a) (fun _ h => by cases h) (by omega)),
                huaLen,
                fun i => narrAt_of_narrSlotAt (narrSlotAt_of_frame (rs := []) (huaN i).1 (fun a _ => hmemE a) (fun _ h => by cases h) (by omega)),
                ⟨hnTermLS1,
                 fun i => by
                   by_cases hi0 : i.val = 0
                   · rw [hi0]; exact hnTerm1Ch
                   · by_cases hi1 : i.val = 1
                     · rw [hi1]; exact hnTerm0Ch
                     · have hget : ([nTerm1, nTerm0] ++ midNodes).getD i.val 0 = midNodes.getD (i.val - 2) 0 := by
                         rcases hk : i.val with _ | _ | k
                         · exact absurd hk hi0
                         · exact absurd hk hi1
                         · rfl
                       rw [hget]; exact (hmidN (i.val - 2) (by omega)).2,
                 fun i => (huaN i).2⟩,
                hregAll, hmemAll⟩
  exact hSign.conseq
    (by unfold FTS_SIGN_MAX_STEPS; norm_num)
    fun t res c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hst, hcyc, hblk, _⟩ _ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
       by unfold FTS_SIGN_MAX_STEPS; omega,
       by unfold ORACLE_QUERY_RISCV_CYCLES at hcyc; omega,
       by unfold FTS_SIGN_BLOCKS; omega⟩

end ShrincsGolfCandidate.Cubic3S.Machine.FtsSign
