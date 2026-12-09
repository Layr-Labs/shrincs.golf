import ShrincsGolfCandidate.M167_2832.SchemeCounts
import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
import ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
import ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof
import ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof
import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof
import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyProof
import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof

/-!
# `M167_2832` Top-Level `vf_start` Stage Lemmas & Boundedness (`VfStartStages.lean`)

Provides the modular stage specs and ideal helpers used by `VerifyProof.lean`:
- `verifyIdeal_bounded`, `authTopRem_fit`, `pkRootOf_eq_iff`, `verifyIdeal_ht_eq`
- `CODE_vf_start` (`0x1000#64`, 92 insns) symbolic basic blocks
- `vf_failHalt_spec` (`[89..91]`), `vf_authTop_spec` (`[30..51]`),
  `vf_dpAndCumA_spec` (`[53..75]`), `vf_tail_spec` (`[77..91]`)
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfStartStages

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsMath
open ShrincsGolfCandidate.M167_2832.Machine.VfWotsDpProof
open ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
open ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyProof
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: `verifyIdeal` Query Boundedness & Semantic Bridges
    ============================================================================ -/

private theorem blocks_le_mem (b : Nat) (hb : b ≤ 6) : b ≤ MEMORY_BYTES / 64 := by
  unfold MEMORY_BYTES; omega

private theorem repStepsM_bounded (rep : Nat → BitVec 256 → Query) (hr : ∀ j x, (rep j x).blocks = 1) :
    ∀ e j x, AllQueriesBounded (repStepsM rep e j x) := by
  intro e
  induction e with
  | zero => intro _ _; exact trivial
  | succ e ih =>
    intro j x
    exact allQueriesBounded_bind (allQueriesBounded_hQuery _ (by rw [hr]; exact blocks_le_mem 1 (by decide)))
      fun _ => ih _ _

private theorem repHashM_bounded (e : Nat) (q : Query) (rep : Nat → BitVec 256 → Query) (hq : q.blocks ≤ 6)
    (hr : ∀ j x, (rep j x).blocks = 1) : AllQueriesBounded (repHashM e q rep) :=
  allQueriesBounded_bind (allQueriesBounded_hQuery _ (blocks_le_mem _ hq)) fun _ => repStepsM_bounded rep hr _ _ _

private theorem bgsGuardChainM_bounded (pos ri owner depth nodeIdx : Nat) :
    ∀ steps start nd, AllQueriesBounded (bgsGuardChainM pos ri owner depth nodeIdx start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; exact trivial
  | succ steps ih =>
    intro start nd
    refine allQueriesBounded_bind (allQueriesBounded_hQuery _ ?_) fun _ => ih _ _
    rw [blocks_wireBgsGuard]; exact blocks_le_mem 1 (by decide)

private theorem bgsVerifyOwnerClimbM_bounded (pos ri owner L : Nat) (eds : List Node) (ds : List Nat) :
    ∀ rem k idx cur, AllQueriesBounded (bgsVerifyOwnerClimbM pos ri owner L eds ds rem k idx cur) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; exact trivial
  | succ rem ih =>
    intro k idx cur
    refine allQueriesBounded_bind (bgsGuardChainM_bounded _ _ _ _ _ _ _ _) fun _ =>
      allQueriesBounded_bind (bgsGuardChainM_bounded _ _ _ _ _ _ _ _) fun _ => ?_
    dsimp only
    by_cases htop : ri ≠ 0 ∧ L - 1 - k = 0
    · rw [if_pos htop]; exact trivial
    · rw [if_neg htop]; exact allQueriesBounded_bind (repHashM_bounded _ _ _ (by rw [blocks_wireBgsNode]; decide) fun _ _ => blocks_wireBgsNodeRep ..) fun _ => ih _ _ _

private theorem bgsVerifyRoundM_bounded (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (childTop : Node × Node) :
    AllQueriesBounded (bgsVerifyRoundM gd p ri childTop) := by
  unfold bgsVerifyRoundM; dsimp only
  split_ifs
  · exact allQueriesBounded_bind (bgsGuardChainM_bounded _ _ _ _ _ _ _ _) fun _ =>
      bgsVerifyOwnerClimbM_bounded _ _ _ _ _ _ _ _ _ _
  · refine allQueriesBounded_bind (allQueriesBounded_hQuery _ ?_) fun _ =>
      allQueriesBounded_bind (allQueriesBounded_pure _) fun _ =>
        bgsVerifyOwnerClimbM_bounded _ _ _ _ _ _ _ _ _ _
    rw [blocks_wireBgsMerge]; exact blocks_le_mem 1 (by decide)

private theorem bgsVerifyRoundsM_bounded (gd : GoodDigest) (p : ParsedSig) :
    ∀ rem cur, AllQueriesBounded (bgsVerifyRoundsM gd p rem cur) := by
  intro rem
  induction rem with
  | zero => intro _; exact trivial
  | succ rem ih =>
    intro cur
    exact allQueriesBounded_bind (bgsVerifyRoundM_bounded gd p rem cur) fun _ => ih _

private theorem bgsVerifyMerkleM_bounded (pos : Nat) :
    ∀ auth k idx cur, AllQueriesBounded (bgsVerifyMerkleM pos k idx auth cur) := by
  intro auth
  induction auth with
  | nil => intro _ _ _; exact trivial
  | cons sib rest ih =>
    intro k idx cur
    refine allQueriesBounded_bind (repHashM_bounded _ _ _ (by rw [blocks_wireBgsMerkle]; decide) fun _ _ => blocks_wireBgsMerkleRep ..) fun _ => ih _ _ _

private theorem bgsVerifyFtsM_bounded (gd : GoodDigest) (p : ParsedSig) :
    AllQueriesBounded (bgsVerifyFtsM gd p) :=
  allQueriesBounded_bind (bgsVerifyRoundsM_bounded gd p _ _) fun _ =>
    allQueriesBounded_bind (bgsVerifyMerkleM_bounded _ _ _ _ _) fun _ => trivial

private theorem htChainM_bounded (ly tree lf ch : Nat) :
    ∀ steps start nd, AllQueriesBounded (htChainM ly tree lf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; exact trivial
  | succ steps ih =>
    intro start nd
    refine allQueriesBounded_bind (allQueriesBounded_hQuery _ ?_) fun _ => ih _ _
    rw [blocks_wireF]; exact blocks_le_mem 1 (by decide)

private theorem htVerifyChainsM_bounded (ly tree lf s1i0 s1i1 chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig) :
    ∀ rem c off acc, AllQueriesBounded (htVerifyChainsM ly tree lf s1i0 s1i1 chainOff wdigs p rem c off acc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; exact trivial
  | succ rem ih =>
    intro c off acc
    exact allQueriesBounded_bind (htChainM_bounded _ _ _ _ _ _ _) fun _ => ih _ _ _

private theorem htVerifyClimbM_bounded (ly tree : Nat) (authList : List Node) :
    ∀ rem k idx cur lastRaw, AllQueriesBounded (htVerifyClimbM ly tree authList rem k idx cur lastRaw) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; exact trivial
  | succ rem ih =>
    intro k idx cur lastRaw
    refine allQueriesBounded_bind (repHashM_bounded _ _ _ (by rw [blocks_wireH]; decide) fun _ _ => blocks_wireHRep ..) fun _ => ih _ _ _ _

private theorem verifyHtLayerM_bounded (gd : GoodDigest) (p : ParsedSig) (authTop : Node)
    (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    AllQueriesBounded (verifyHtLayerM gd p authTop ly hly curLeft curRight) := by
  unfold verifyHtLayerM
  refine allQueriesBounded_bind (allQueriesBounded_hQuery _ ?_) fun wa => ?_
  · rw [blocks_wireHWots]; exact blocks_le_mem 1 (by decide)
  · cases decodeHWotsCarry ly wa with
    | none => exact trivial
    | some pr =>
      rcases pr with ⟨wdigs, tDec⟩; dsimp only
      cases auth0Reconstruct ly (p.auth0Rem ⟨ly, hly⟩) tDec with
      | none => exact trivial
      | some auth0 =>
        dsimp only
        refine allQueriesBounded_bind (htVerifyChainsM_bounded _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
          allQueriesBounded_bind (repHashM_bounded _ _ _ (by rw [blocks_wireWotsLeaf])
            fun _ _ => blocks_wireWotsLeafRep ..) fun _ => ?_
        · by_cases hlt3 : ly < 3
          · rw [if_pos hlt3]; exact allQueriesBounded_bind (htVerifyClimbM_bounded _ _ _ _ _ _ _ _) fun _ => trivial
          · rw [if_neg hlt3]; exact allQueriesBounded_bind (htVerifyClimbM_bounded _ _ _ _ _ _ _ _) fun _ => trivial

theorem verifyIdeal_bounded (pk : PublicKey) (msg : Message) (raw : Sig) :
    AllQueriesBounded (verifyIdeal pk msg raw) := by
  unfold verifyIdeal
  cases decodeSig raw with
  | none => exact trivial
  | some p =>
    dsimp only
    refine allQueriesBounded_bind (allQueriesBounded_hQuery _ ?_) fun hAns => ?_
    · rw [blocks_wireHMsg]; exact blocks_le_mem 1 (by decide)
    · cases decodeHMsgCarry hAns with
      | none => exact trivial
      | some pr =>
        rcases pr with ⟨gd, carryMsg⟩; dsimp only
        cases authTopReconstruct p.authTopRem carryMsg with
        | none => exact trivial
        | some authTop =>
          dsimp only
          refine allQueriesBounded_bind (bgsVerifyFtsM_bounded gd p) fun bgs => ?_
          rcases bgs with ⟨bgsL, bgsR⟩; dsimp only
          refine allQueriesBounded_bind (verifyHtLayerM_bounded gd p authTop 0 (by decide) bgsL bgsR) fun r0 => ?_
          cases r0 with
          | none => exact trivial
          | some x0 =>
            rcases x0 with ⟨⟨l0, r0n⟩, _⟩; dsimp only
            refine allQueriesBounded_bind (verifyHtLayerM_bounded gd p authTop 1 (by decide) l0 r0n) fun r1 => ?_
            cases r1 with
            | none => exact trivial
            | some x1 =>
              rcases x1 with ⟨⟨l1, r1n⟩, _⟩; dsimp only
              refine allQueriesBounded_bind (verifyHtLayerM_bounded gd p authTop 2 (by decide) l1 r1n) fun r2 => ?_
              cases r2 with
              | none => exact trivial
              | some x2 =>
                rcases x2 with ⟨⟨l2, r2n⟩, _⟩; dsimp only
                refine allQueriesBounded_bind (verifyHtLayerM_bounded gd p authTop 3 (by decide) l2 r2n) fun r3 => ?_
                cases r3 with
                | none => exact trivial
                | some x3 =>
                  rcases x3 with ⟨⟨_, _⟩, _⟩; dsimp only
                  exact allQueriesBounded_bind (repHashM_bounded _ _ _ (by rw [blocks_wireH]; decide) fun _ _ => blocks_wireHRep ..) fun _ =>
                    allQueriesBounded_bind (repHashM_bounded _ _ _ (by rw [blocks_wireH]; decide) fun _ _ => blocks_wireHRep ..) fun _ => trivial

theorem authTopRem_fit {rem carry : Nat}
    (hrem : rem < AUTH_TOP_HI_RADIX * 2 ^ 104) (hcarry : carry < HMSG_T_MSG) :
    2 * (rem * HMSG_T_MSG + carry) < 2 ^ 128 := by
  have hrem1 : rem + 1 ≤ 16 * 2 ^ 104 := hrem
  have hmul : (rem + 1) * 96800 ≤ 16 * 2 ^ 104 * 96800 := Nat.mul_le_mul_right 96800 hrem1
  have h1 : rem * 96800 + carry < (rem + 1) * 96800 := by
    rw [Nat.add_mul, Nat.one_mul]; unfold HMSG_T_MSG at hcarry; omega
  have hcoef : 2 * (16 * 96800) ≤ 2 ^ 24 := by decide
  have h2 : 2 * (16 * 2 ^ 104 * 96800) ≤ 2 ^ 24 * 2 ^ 104 := by
    rw [show 2 * (16 * 2 ^ 104 * 96800) = (2 * (16 * 96800)) * 2 ^ 104 by ring]
    exact Nat.mul_le_mul_right _ hcoef
  have h128 : 2 ^ 24 * 2 ^ 104 = 2 ^ 128 := by rw [← pow_add]
  unfold HMSG_T_MSG; omega

private theorem u128_shl1 {W : Nat} (hW : 2 * W < 2 ^ 128) :
    let lo : Word := BitVec.ofNat 64 (W % 2 ^ 64)
    let hi : Word := BitVec.ofNat 64 (W / 2 ^ 64)
    (lo <<< 1) = BitVec.ofNat 64 ((2 * W) % 2 ^ 64) ∧
    ((hi <<< 1) ||| (lo >>> 63)) = BitVec.ofNat 64 ((2 * W) / 2 ^ 64) := by
  intro lo hi
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hW_hi : W / 2 ^ 64 < 2 ^ 63 := by
    have : 2 * (W / 2 ^ 64) < 2 ^ 64 := by
      have hdm := Nat.div_add_mod W (2 ^ 64)
      have : 2 ^ 64 * (2 * (W / 2 ^ 64)) ≤ 2 * W := by
        calc 2 ^ 64 * (2 * (W / 2 ^ 64)) = 2 * (2 ^ 64 * (W / 2 ^ 64)) := by ring
        _ ≤ 2 * W := by omega
      exact Nat.lt_of_mul_lt_mul_left (by omega : 2 ^ 64 * (2 * (W / 2 ^ 64)) < 2 ^ 64 * 2 ^ 64)
    omega
  have hW_lo : W % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt W (by positivity)
  have hbit_lt : (W % 2 ^ 64) / 2 ^ 63 < 2 := by
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [pow_succ']
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt hW_lo, Nat.shiftLeft_eq, pow_one,
      BitVec.toNat_ofNat, show (W % 2 ^ 64) * 2 % 2 ^ 64 = (2 * W) % 2 ^ 64 by
        rw [Nat.mul_comm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod], Nat.mod_mod]
  · rw [bv_shr_ofNat_eq (W % 2 ^ 64) 63 hW_lo, BitVec.or_comm]
    rw [bv_or_shift_eq_add (by omega : (W % 2 ^ 64) / 2 ^ 63 < 2 ^ 1) (by decide) (by omega)]
    congr 1
    have hdm := Nat.div_add_mod W (2 ^ 64)
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by rw [pow_succ']
    omega

theorem verifyIdeal_ht_eq (gd : GoodDigest) (p : ParsedSig) (authTop bgsL bgsR : Node) (pk : PublicKey) :
    (do
      match ← verifyHtLayerM gd p authTop 0 (by decide) bgsL bgsR with
      | none => pure false
      | some ((l0, r0), _) =>
        match ← verifyHtLayerM gd p authTop 1 (by decide) l0 r0 with
        | none => pure false
        | some ((l1, r1), _) =>
          match ← verifyHtLayerM gd p authTop 2 (by decide) l1 r1 with
          | none => pure false
          | some ((l2, r2), _) =>
            match ← verifyHtLayerM gd p authTop 3 (by decide) l2 r2 with
            | none => pure false
            | some ((curH, aTop), _) => do
                let topBit := (gd.lf3.val / 256) % 2
                let raw0 ← htNodeHashM 3 0 0 8
                  (if topBit = 0 then curH else aTop) (if topBit = 0 then aTop else curH)
                let aTop1 := aTop ||| 1#129
                let raw1 ← htNodeHashM 3 0 0 8
                  (if topBit = 0 then curH else aTop1) (if topBit = 0 then aTop1 else curH)
                pure (pkRootOf raw0 == pk || pkRootOf raw1 == pk)) =
    htVerifyIdealM pk gd p authTop bgsL bgsR := rfl

/-! ============================================================================
    SECTION 2: `CODE_vf_start` Symbolic Basic Blocks & Stage Lemmas
    ============================================================================ -/

theorem vfSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = sliceCode CODE_vf_start off len) (hlen : off + len ≤ CODE_vf_start.length) :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_vf_start off len hlen

def vfBlkBr1         : List (BitVec 32) := sliceCode CODE_vf_start 1 1
def vfBlkHMsg        : List (BitVec 32) := sliceCode CODE_vf_start 2 22
def vfBlkBr2         : List (BitVec 32) := sliceCode CODE_vf_start 26 1
def vfBlkPreDec      : List (BitVec 32) := sliceCode CODE_vf_start 27 2
def vfBlkAuthTop     : List (BitVec 32) := sliceCode CODE_vf_start 30 15
def vfBlkAuthTopChk  : List (BitVec 32) := sliceCode CODE_vf_authtop_recon 0 8
def vfBlkAuthTopFail : List (BitVec 32) := sliceCode CODE_vf_authtop_recon 8 1
def vfBlkAuthTopSt   : List (BitVec 32) := sliceCode CODE_vf_authtop_recon 9 6
def vfBlkDpPrepA     : List (BitVec 32) := sliceCode CODE_vf_start 53 10
def vfBlkDpPrepB     : List (BitVec 32) := sliceCode CODE_vf_start 64 4
def vfBlkHtPrep      : List (BitVec 32) := sliceCode CODE_vf_start 70 6
def vfBlkBr3         : List (BitVec 32) := sliceCode CODE_vf_start 77 1
def vfBlkJOk         : List (BitVec 32) := sliceCode CODE_vf_start 78 1
def vfBlkOk          : List (BitVec 32) := sliceCode CODE_vf_start 86 2
def vfBlkFail        : List (BitVec 32) := sliceCode CODE_vf_start 89 2

shrincs_block vfSymBr1         := symRun {} vfBlkBr1         0x1000#64 4
shrincs_block vfSymHMsg        := symRun {} vfBlkHMsg        0x1000#64 26
shrincs_block vfSymBr2         := symRun {} vfBlkBr2         0x1000#64 4
shrincs_block vfSymPreDec      := symRun {} vfBlkPreDec      0x1000#64 4
shrincs_block vfSymAuthTop     := symRun {} vfBlkAuthTop     0x1000#64 18
shrincs_block vfSymAuthTopChk  := symRun {} vfBlkAuthTopChk  0x1000#64 12
shrincs_block vfSymAuthTopFail := symRun {} vfBlkAuthTopFail 0x1000#64 4
shrincs_block vfSymAuthTopSt   := symRun {} vfBlkAuthTopSt   0x1000#64 10
shrincs_block vfSymDpPrepA     := symRun {} vfBlkDpPrepA     0x1000#64 14
shrincs_block vfSymDpPrepB     := symRun {} vfBlkDpPrepB     0x1000#64 8
shrincs_block vfSymHtPrep      := symRun {} vfBlkHtPrep      0x1000#64 10
shrincs_block vfSymBr3         := symRun {} vfBlkBr3         0x1000#64 4
shrincs_block vfSymJOk         := symRun {} vfBlkJOk         0x1000#64 4
shrincs_block vfSymOk          := symRun {} vfBlkOk          0x1000#64 4
shrincs_block vfSymFail        := symRun {} vfBlkFail        0x1000#64 4

theorem vfIndepBr1         : allPcIndep vfBlkBr1         = true := rfl
theorem vfIndepHMsg        : allPcIndep vfBlkHMsg        = true := rfl
theorem vfIndepBr2         : allPcIndep vfBlkBr2         = true := rfl
theorem vfIndepPreDec      : allPcIndep vfBlkPreDec      = true := rfl
theorem vfIndepAuthTop     : allPcIndep vfBlkAuthTop     = true := rfl
theorem vfIndepAuthTopChk  : allPcIndep vfBlkAuthTopChk  = true := rfl
theorem vfIndepAuthTopFail : allPcIndep vfBlkAuthTopFail = true := rfl
theorem vfIndepAuthTopSt   : allPcIndep vfBlkAuthTopSt   = true := rfl
theorem vfIndepDpPrepA     : allPcIndep vfBlkDpPrepA     = true := rfl
theorem vfIndepDpPrepB     : allPcIndep vfBlkDpPrepB     = true := rfl
theorem vfIndepHtPrep      : allPcIndep vfBlkHtPrep      = true := rfl
theorem vfIndepBr3         : allPcIndep vfBlkBr3         = true := rfl
theorem vfIndepJOk         : allPcIndep vfBlkJOk         = true := rfl
theorem vfIndepOk          : allPcIndep vfBlkOk          = true := rfl
theorem vfIndepFail        : allPcIndep vfBlkFail        = true := rfl

theorem vfMemNilBr1         : vfSymBr1.res.st.mem         = [] := rfl
theorem vfMemNilBr2         : vfSymBr2.res.st.mem         = [] := rfl
theorem vfMemNilPreDec      : vfSymPreDec.res.st.mem      = [] := rfl
theorem vfMemNilAuthTop     : vfSymAuthTop.res.st.mem     = [] := rfl
theorem vfMemNilAuthTopChk  : vfSymAuthTopChk.res.st.mem  = [] := rfl
theorem vfMemNilAuthTopFail : vfSymAuthTopFail.res.st.mem = [] := rfl
theorem vfMemNilDpPrepA     : vfSymDpPrepA.res.st.mem     = [] := rfl
theorem vfMemNilDpPrepB     : vfSymDpPrepB.res.st.mem     = [] := rfl
theorem vfMemNilHtPrep      : vfSymHtPrep.res.st.mem      = [] := rfl
theorem vfMemNilBr3         : vfSymBr3.res.st.mem         = [] := rfl
theorem vfMemNilJOk         : vfSymJOk.res.st.mem         = [] := rfl
theorem vfMemNilOk          : vfSymOk.res.st.mem          = [] := rfl
theorem vfMemNilFail        : vfSymFail.res.st.mem        = [] := rfl

theorem vf_failHalt_spec (u : MachineState) (hpc : u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89)) :
    ∃ v, Steps verifyImage u 2 2 v ∧
      fetch verifyImage v = some (.base .ECALL) ∧
      v.getReg .x5 = 1#64 ∧ v.getReg .x10 = 1#64 := by
  have hst := symRun_reloc vfSymFail vfIndepFail (vfSub 89 2 vfBlkFail rfl (by decide)) u hpc
    (by simp [Result.obligs, vfSymFail.res, Oblig.all])
  set v := vfSymFail.res.st.toState u (vfSymFail.res.pc.eval u + ((0x1000#64 + BitVec.ofNat 64 (4 * 89)) - 0x1000#64)) with hv
  have hv_pc : v.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 91) := by
    rw [hv, SymState.toState_pc]; simp only [vfSymFail.res, E.eval]; decide
  refine ⟨v, Steps.of_eq hst (by simp [vfSymFail.res]) (by simp [vfSymFail.res]),
    by rw [CodeAt.fetch_at codeAt_VF_vf_start 91 0x00000073#32 rfl v hv_pc, decode_ecall],
    by rw [hv, SymState.toState_getReg]; simp [vfSymFail.res, RegFile.get, E.eval],
    by rw [hv, SymState.toState_getReg]; simp [vfSymFail.res, RegFile.get, E.eval]⟩

/-- The top sibling (`b_omit_top = 1`, shifted left by 1) is compared with `MERKLE_RADIX authTopExtra = 11520 * 2^112`. -/
private theorem authTop_ult {V : Nat} (hV : V < 2 ^ 128) :
    (BitVec.ofNat 64 (V / 2 ^ 64) >>> 48).ult 11520#64 = true ↔ V < MERKLE_RADIX authTopExtra := by
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hhi : V / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [show MERKLE_RADIX authTopExtra = 11520 * 2 ^ 112 from rfl, BitVec.ult,
    bv_shr_ofNat_toNat _ 48 hhi, show (11520#64 : Word).toNat = 11520 from rfl, decide_eq_true_eq]
  omega

private theorem node_parts_of_lt_pow128 {V : Nat} (hV : V < 2 ^ 128) :
    nodeLo0 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V % 2 ^ 64) ∧
    nodeLo1 (BitVec.ofNat 129 V) = BitVec.ofNat 64 (V / 2 ^ 64) ∧
    BitVec.ofNat 64 (nodeHiBit (BitVec.ofNat 129 V)) = 0#64 := by
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have hV_hi : V / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  have hV129 : V < 2 ^ 129 := lt_trans hV (by decide)
  have hnd : (BitVec.ofNat 129 V).toNat = V := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hV129]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hnd, bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hnd, Nat.mod_eq_of_lt hV_hi, bv_ofNat_toNat_of_lt hV_hi]
  · unfold nodeHiBit
    have hbit : (BitVec.ofNat 129 V).getLsbD 128 = false := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true (by decide : 128 < 129), Bool.true_and,
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hV]
      rfl
    rw [hbit]; rfl

/-- Stage `[30..44]` + `CODE_vf_authtop_recon`: reconstructs `authTop = 2*(rem*T + carry)` and stores at `ADDR_AUTH_TOP`. -/
theorem vf_authTop_spec (p : ParsedSig) (carryMsg : Nat) (hcarry : carryMsg < HMSG_T_MSG)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30))
    (hro : RodataAt s) (hsig : SigInMem s p) (hx8 : s.getReg .x8 = BitVec.ofNat 64 carryMsg) :
    match authTopReconstruct p.authTopRem carryMsg with
    | none =>
        ∃ st cyc t, st ≤ 30 ∧ cyc ≤ 45 ∧ Steps verifyImage s st cyc t ∧
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89)
    | some authTop =>
        ∃ st cyc t, st ≤ 35 ∧ cyc ≤ 50 ∧ Steps verifyImage s st cyc t ∧
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 52) ∧
          NodeAt t ADDR_AUTH_TOP authTop ∧
          t.getReg .x2 = s.getReg .x2 ∧
          MemEqOutside [(0x1340, 0x1358)] s t := by
  have hst1 := symRun_reloc vfSymAuthTop vfIndepAuthTop (vfSub 30 15 vfBlkAuthTop rfl (by decide)) s hpc
    (by simp [Result.obligs, vfSymAuthTop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
  set u1 := vfSymAuthTop.res.st.toState s
    (vfSymAuthTop.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s u1 :=
    SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil vfMemNilAuthTop s _
  have hu1_pc : u1.pc = 0x2a04#64 := by
    rw [hu1, SymState.toState_pc]; simp only [vfSymAuthTop.res, E.eval]; decide
  have hremLo : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.topRemLo
  have hremHi : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.topRemHi
  have hTmsg : s.getMem 16775472#64 = BitVec.ofNat 64 HMSG_T_MSG := hro.hmsgConsts.2.2.2.2.2.2.1
  have hfit2 := authTopRem_fit hsig.enc.2.1 hcarry
  have hfit : p.authTopRem * HMSG_T_MSG + carryMsg < 2 ^ 128 := by omega
  have hm := u128_mul_add_merkle (rem := p.authTopRem) (T := HMSG_T_MSG) (carry := carryMsg)
    (by decide) (by unfold HMSG_T_MSG at hcarry; omega) hfit
  dsimp only at hm
  set W := p.authTopRem * HMSG_T_MSG + carryMsg
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (W % 2 ^ 64) := by
    rw [← hm.1]; simp only [hu1, SymState.toState_getReg, vfSymAuthTop.res, RegFile.get, E.eval, BinOp.eval,
      hremLo, hTmsg, hx8]
  have hu1_30 : u1.getReg .x30 = BitVec.ofNat 64 (W / 2 ^ 64) := by
    rw [← hm.2.1]; simp only [hu1, SymState.toState_getReg, vfSymAuthTop.res, RegFile.get, E.eval, BinOp.eval,
      hremLo, hremHi, hTmsg, hx8, BitVec.ult]
  -- `CODE_vf_authtop_recon [0..7]` shift left by 1 + range check `< 11520`
  have hsubChk : CodeAt verifyImage 0x2a04#64 vfBlkAuthTopChk := by
    simpa [vfBlkAuthTopChk, sliceCode] using CodeAt.sub codeAt_VF_authtop_recon 0 8 (by decide)
  have hstChk := symRun_reloc vfSymAuthTopChk vfIndepAuthTopChk hsubChk u1 hu1_pc
    (by simp [Result.obligs, vfSymAuthTopChk.res, Oblig.all])
  set u2 := vfSymAuthTopChk.res.st.toState u1 (vfSymAuthTopChk.res.pc.eval u1 + (0x2a04#64 - 0x1000#64)) with hu2
  have hreg2 : RegsPreserved [.x6, .x29, .x30, .x31] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil vfMemNilAuthTopChk u1 _ a).trans (hmem1 a)
  have hsh := u128_shl1 hfit2
  dsimp only at hsh
  have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 ((2 * W) % 2 ^ 64) := by
    simp only [hu2, SymState.toState_getReg, vfSymAuthTopChk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_29, show (1#64 : Word).toNat % 64 = 1 from rfl]; exact hsh.1
  have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 ((2 * W) / 2 ^ 64) := by
    simp only [hu2, SymState.toState_getReg, vfSymAuthTopChk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_29, hu1_30, show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl]
    exact hsh.2
  have hcmp : (BitVec.ofNat 64 ((2 * W) / 2 ^ 64) >>> 48).ult 11520#64 = true ↔ 2 * W < MERKLE_RADIX authTopExtra :=
    authTop_ult hfit2
  unfold authTopReconstruct
  dsimp only
  by_cases hlt : 2 * W < MERKLE_RADIX authTopExtra
  · rw [if_pos hlt]
    have hult_true : (BitVec.ofNat 64 ((2 * W) / 2 ^ 64) >>> 48).ult 11520#64 = true := hcmp.mpr hlt
    have hu2_pc : u2.pc = 0x2a04#64 + BitVec.ofNat 64 (4 * 9) := by
      rw [hu2, SymState.toState_pc]
      simp only [vfSymAuthTopChk.res, E.eval, BinOp.eval, CmpOp.eval, hu1_29, hu1_30,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl,
        show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (12288#64 : Word) + 18446744073709550848#64 = 11520#64 from rfl, hsh.2, hult_true, ↓reduceIte]
      decide
    have hsubSt : CodeAt verifyImage (0x2a04#64 + BitVec.ofNat 64 (4 * 9)) vfBlkAuthTopSt := by
      simpa [vfBlkAuthTopSt, sliceCode] using CodeAt.sub codeAt_VF_authtop_recon 9 6 (by decide)
    have hstSt := symRun_reloc vfSymAuthTopSt vfIndepAuthTopSt hsubSt u2 hu2_pc
      (by simp [Result.obligs, vfSymAuthTopSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
    set u3 := vfSymAuthTopSt.res.st.toState u2
      (vfSymAuthTopSt.res.pc.eval u2 + ((0x2a04#64 + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hu3
    have hreg3 : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved (by decide) u2 _
    have hparts := node_parts_of_lt_pow128 hfit2
    refine ⟨vfSymAuthTop.res.steps + vfSymAuthTopChk.res.steps + vfSymAuthTopSt.res.steps,
      vfSymAuthTop.res.cycles + vfSymAuthTopChk.res.cycles + vfSymAuthTopSt.res.cycles, u3,
      by simp [vfSymAuthTop.res, vfSymAuthTopChk.res, vfSymAuthTopSt.res],
      by simp [vfSymAuthTop.res, vfSymAuthTopChk.res, vfSymAuthTopSt.res],
      (hst1.trans hstChk).trans hstSt,
      by rw [hu3, SymState.toState_pc]; simp only [vfSymAuthTopSt.res, E.eval]; decide,
      ⟨by rw [hu3, SymState.toState_getMem]
          simp only [vfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hu2_29,
            show (4928#64 : Word) ≠ 4944#64 by decide, show (4928#64 : Word) ≠ 4936#64 by decide, ↓reduceIte]
          exact hparts.1.symm,
       by rw [hu3, SymState.toState_getMem]
          simp only [vfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hu2_30,
            show (4936#64 : Word) ≠ 4944#64 by decide, show (4928#64 : Word) + 8#64 = 4936#64 from rfl, ↓reduceIte]
          exact hparts.2.1.symm,
       by rw [hu3, SymState.toState_getMem]
          simp only [vfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP,
            show (4928#64 : Word) + 16#64 = 4944#64 from rfl, ↓reduceIte]
          exact hparts.2.2.symm⟩,
      by rw [hreg3 .x2 (by decide), hreg2 .x2 (by decide), hreg1 .x2 (by decide)],
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
          intro kv hkv; simp only [vfSymAuthTopSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [Addr.eval, E.eval, BinOp.eval] at h1
            first | (change a.toNat = 0x1340 at h1; omega)
                  | (change a.toNat = 0x1348 at h1; omega)
                  | (change a.toNat = 0x1350 at h1; omega))), hmem2]⟩
  · rw [if_neg hlt]
    have hult_false : (BitVec.ofNat 64 ((2 * W) / 2 ^ 64) >>> 48).ult 11520#64 = false := by
      cases hc : (BitVec.ofNat 64 ((2 * W) / 2 ^ 64) >>> 48).ult 11520#64
      · rfl
      · exact False.elim (hlt (hcmp.mp hc))
    have hu2_pc : u2.pc = 0x2a04#64 + BitVec.ofNat 64 (4 * 8) := by
      rw [hu2, SymState.toState_pc]
      simp only [vfSymAuthTopChk.res, E.eval, BinOp.eval, CmpOp.eval, hu1_29, hu1_30,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl,
        show (48#64 : Word).toNat % 64 = 48 from rfl,
        show (12288#64 : Word) + 18446744073709550848#64 = 11520#64 from rfl, hsh.2, hult_false,
        Bool.false_eq_true, ↓reduceIte]
      decide
    have hsubFail : CodeAt verifyImage (0x2a04#64 + BitVec.ofNat 64 (4 * 8)) vfBlkAuthTopFail := by
      simpa [vfBlkAuthTopFail, sliceCode] using CodeAt.sub codeAt_VF_authtop_recon 8 1 (by decide)
    have hstFail := symRun_reloc vfSymAuthTopFail vfIndepAuthTopFail hsubFail u2 hu2_pc
      (by simp [Result.obligs, vfSymAuthTopFail.res, Oblig.all])
    set u3 := vfSymAuthTopFail.res.st.toState u2
      (vfSymAuthTopFail.res.pc.eval u2 + ((0x2a04#64 + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hu3
    exact ⟨vfSymAuthTop.res.steps + vfSymAuthTopChk.res.steps + vfSymAuthTopFail.res.steps,
      vfSymAuthTop.res.cycles + vfSymAuthTopChk.res.cycles + vfSymAuthTopFail.res.cycles, u3,
      by simp [vfSymAuthTop.res, vfSymAuthTopChk.res, vfSymAuthTopFail.res],
      by simp [vfSymAuthTop.res, vfSymAuthTopChk.res, vfSymAuthTopFail.res],
      (hst1.trans hstChk).trans hstFail,
      by rw [hu3, SymState.toState_pc]; simp only [vfSymAuthTopFail.res, E.eval]; decide⟩

/-- Stage `[53..75]`: saves `(bgsL, bgsR)`, builds `DP0_A`, `DP0_B`, calls no-op `build_cum_a`, and restores `(bgsL, bgsR)`. -/
theorem vf_dpAndCumA_spec (bgsL bgsR : Node)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 53))
    (hzero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0#64)
    (hx10 : s.getReg .x10 = nodeLo0 bgsL) (hx11 : s.getReg .x11 = nodeLo1 bgsL)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hx13 : s.getReg .x13 = nodeLo0 bgsR) (hx14 : s.getReg .x14 = nodeLo1 bgsR)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    ∃ st cyc t, st ≤ 51000 ∧ cyc ≤ 51000 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 76) ∧
      Dp0InMem t ADDR_DP0_A 11 43 397 ∧
      Dp0InMem t ADDR_DP0_B 10 65 520 ∧
      t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x10 = nodeLo0 bgsL ∧ t.getReg .x11 = nodeLo1 bgsL ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL) ∧
      t.getReg .x13 = nodeLo0 bgsR ∧ t.getReg .x14 = nodeLo1 bgsR ∧
      t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR) ∧
      MemEqOutside [(0x10000, 0x40000)] s t := by
  have hstP1 := symRun_reloc vfSymDpPrepA vfIndepDpPrepA (vfSub 53 10 vfBlkDpPrepA rfl (by decide)) s hpc
    (by simp [Result.obligs, vfSymDpPrepA.res, Oblig.all])
  set u1 := vfSymDpPrepA.res.st.toState s
    (vfSymDpPrepA.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 53)) - 0x1000#64)) with hu1
  have hu1_pc : u1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 63) := by
    rw [hu1, SymState.toState_pc]; simp only [vfSymDpPrepA.res, E.eval]; decide
  have hregP1 : RegsPreserved [.x9, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x21, .x22] s u1 :=
    SymState.regsPreserved (by decide) s _
  have hmemP1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil vfMemNilDpPrepA s _
  have hu1_s : u1.getReg .x9 = nodeLo0 bgsL ∧ u1.getReg .x18 = nodeLo1 bgsL ∧
      u1.getReg .x19 = BitVec.ofNat 64 (nodeHiBit bgsL) ∧
      u1.getReg .x20 = nodeLo0 bgsR ∧ u1.getReg .x21 = nodeLo1 bgsR ∧
      u1.getReg .x22 = BitVec.ofNat 64 (nodeHiBit bgsR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [hu1, SymState.toState_getReg, vfSymDpPrepA.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx11, hx12, hx13, hx14, hx15, BitVec.add_zero]
  have hfjA : fetch verifyImage u1 = some (.base (.JAL .x1 1372#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 63 0x55c000ef#32 rfl u1 hu1_pc]; rfl
  have hstJA := Steps.of_jal_ra hfjA
  set u1a := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 1372#21) with hu1a
  obtain ⟨u2, stA, cycA, hstA_le, hcycA_le, hstA, hu2_pc, hdpA2, hregA, hmemA⟩ :=
    buildDp0Only_spec codeAt_VF_build_dp0_only (tblBase := ADDR_DP0_A) (by decide) (by decide)
      11 43 397 (by decide) (by decide) (by decide) (by decide) (by decide) u1a
      (by change u1.pc + _ = _; rw [hu1_pc]; decide)
      (fun a h1 h2 => by rw [hu1a, jal_getMem, hmemP1]; exact hzero a (by change 0x10000 ≤ a.toNat at h1; omega) (by change a.toNat < 0x10000 + 12 * 8192 at h2; omega))
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, vfSymDpPrepA.res, RegFile.get, E.eval, ADDR_DP0_A])
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, vfSymDpPrepA.res, RegFile.get, E.eval])
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, vfSymDpPrepA.res, RegFile.get, E.eval])
      (by rw [hu1a, jal_getReg_ne _ _ _ (by decide)]; simp [hu1, vfSymDpPrepA.res, RegFile.get, E.eval])
  have hstA_bd : stA ≤ 22000 := le_trans hstA_le dp0RowsCost_A_st
  have hcycA_bd : cycA ≤ 22000 := le_trans hcycA_le dp0RowsCost_A_cyc
  have hu2_pc' : u2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 64) := by
    rw [hu2_pc, hu1a, jal_getReg_x1, hu1_pc]; decide
  have hstP2 := symRun_reloc vfSymDpPrepB vfIndepDpPrepB (vfSub 64 4 vfBlkDpPrepB rfl (by decide)) u2 hu2_pc'
    (by simp [Result.obligs, vfSymDpPrepB.res, Oblig.all])
  set u3 := vfSymDpPrepB.res.st.toState u2
    (vfSymDpPrepB.res.pc.eval u2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 64)) - 0x1000#64)) with hu3
  have hu3_pc : u3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68) := by
    rw [hu3, SymState.toState_pc]; simp only [vfSymDpPrepB.res, E.eval]; decide
  have hregP2 : RegsPreserved [.x10, .x11, .x12, .x13] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmemP2 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil vfMemNilDpPrepB u2 _
  have hfjB : fetch verifyImage u3 = some (.base (.JAL .x1 1352#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 68 0x548000ef#32 rfl u3 hu3_pc]; rfl
  have hstJB := Steps.of_jal_ra hfjB
  set u3a := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 1352#21) with hu3a
  obtain ⟨u4, stB, cycB, hstB_le, hcycB_le, hstB, hu4_pc, hdpB4, hregB, hmemB⟩ :=
    buildDp0Only_spec codeAt_VF_build_dp0_only (tblBase := ADDR_DP0_B) (by decide) (by decide)
      10 65 520 (by decide) (by decide) (by decide) (by decide) (by decide) u3a
      (by change u3.pc + _ = _; rw [hu3_pc]; decide)
      (fun a h1 h2 => by
        rw [hu3a, jal_getMem, hmemP2,
          hmemA a (by intro r hr; simp at hr; subst hr; right; change 0x28000 ≤ a.toNat at h1; change 0x10000 + 12 * 8192 ≤ a.toNat; omega),
          hu1a, jal_getMem, hmemP1]
        exact hzero a (by change 0x28000 ≤ a.toNat at h1; omega) (by change a.toNat < 0x28000 + 12 * 8192 at h2; omega))
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval, ADDR_DP0_B])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval])
  have hstB_bd : stB ≤ 28800 := le_trans hstB_le dp0RowsCost_B_st
  have hcycB_bd : cycB ≤ 28800 := le_trans hcycB_le dp0RowsCost_B_cyc
  have hu4_pc' : u4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 69) := by
    rw [hu4_pc, hu3a, jal_getReg_x1, hu3_pc]; decide
  have hdpA4 : Dp0InMem u4 ADDR_DP0_A 11 43 397 :=
    hdpA2.of_memEqOutside (ranges := [(0x28000, 0x40000)])
      (fun a ha => by rw [hmemB a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)), hu3a, jal_getMem, hmemP2])
      (by decide) (by decide) (by decide) (by intro r hr; simp at hr; subst hr; right; decide)
  have hfjC : fetch verifyImage u4 = some (.base (.JAL .x1 1568#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 69 0x620000ef#32 rfl u4 hu4_pc']; rfl
  have hstJC := Steps.of_jal_ra hfjC
  set u4a := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 1568#21) with hu4a
  have hstC := buildCumA_spec codeAt_VF_build_cum_a u4a (by change u4.pc + _ = _; rw [hu4_pc']; decide)
  set u5 := u4a.setPC (u4a.getReg .x1 &&& ~~~1#64) with hu5
  have hu5_pc' : u5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70) := by
    change u4a.getReg .x1 &&& ~~~1#64 = _; rw [hu4a, jal_getReg_x1, hu4_pc']; decide
  have hstP3 := symRun_reloc vfSymHtPrep vfIndepHtPrep (vfSub 70 6 vfBlkHtPrep rfl (by decide)) u5 hu5_pc'
    (by simp [Result.obligs, vfSymHtPrep.res, Oblig.all])
  set t := vfSymHtPrep.res.st.toState u5
    (vfSymHtPrep.res.pc.eval u5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with ht
  have hregP3 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u5 t := SymState.regsPreserved (by decide) u5 _
  have hmemP3 : ∀ a, t.getMem a = u4.getMem a := fun a => by
    rw [SymState.memEq_of_nil vfMemNilHtPrep u5 _, hu5, MachineState.getMem_setPC, hu4a, jal_getMem]
  have hsaved : ∀ r, r ∉ (.x1 :: wotsDpClob) → r ∉ ([.x10, .x11, .x12, .x13] : List Reg) →
      u5.getReg r = u1.getReg r := fun r hr1 hr2 => by
    have hne1 : r ≠ .x1 := fun h => hr1 (by simp [h])
    have hrw : r ∉ wotsDpClob := fun h => hr1 (by simp [h])
    rw [hu5, MachineState.getReg_setPC, hu4a, jal_getReg_ne _ _ _ hne1, hregB r hrw, hu3a, jal_getReg_ne _ _ _ hne1,
      hregP2 r hr2, hregA r hrw, hu1a, jal_getReg_ne _ _ _ hne1]
  have htot := ((((((hstP1.trans hstJA).trans hstA).trans hstP2).trans hstJB).trans hstB).trans hstJC).trans (hstC.trans hstP3)
  refine ⟨_, _, t,
    by simp [vfSymDpPrepA.res, vfSymDpPrepB.res, vfSymHtPrep.res]; omega,
    by simp [vfSymDpPrepA.res, vfSymDpPrepB.res, vfSymHtPrep.res]; omega,
    htot,
    by rw [ht, SymState.toState_pc]; simp only [vfSymHtPrep.res, E.eval]; decide,
    hdpA4.of_memEqOutside (ranges := []) (fun a _ => hmemP3 a) (by decide) (by decide) (by decide) (by intro _ h; cases h),
    hdpB4.of_memEqOutside (ranges := []) (fun a _ => hmemP3 a) (by decide) (by decide) (by decide) (by intro _ h; cases h),
    by rw [hregP3 .x2 (by decide), hsaved .x2 (by decide) (by decide), hregP1 .x2 (by decide)],
    by simp only [ht, SymState.toState_getReg, vfSymHtPrep.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
       rw [hsaved .x9 (by decide) (by decide), hu1_s.1],
    by simp only [ht, SymState.toState_getReg, vfSymHtPrep.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
       rw [hsaved .x18 (by decide) (by decide), hu1_s.2.1],
    by simp only [ht, SymState.toState_getReg, vfSymHtPrep.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
       rw [hsaved .x19 (by decide) (by decide), hu1_s.2.2.1],
    by simp only [ht, SymState.toState_getReg, vfSymHtPrep.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
       rw [hsaved .x20 (by decide) (by decide), hu1_s.2.2.2.1],
    by simp only [ht, SymState.toState_getReg, vfSymHtPrep.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
       rw [hsaved .x21 (by decide) (by decide), hu1_s.2.2.2.2.1],
    by simp only [ht, SymState.toState_getReg, vfSymHtPrep.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
       rw [hsaved .x22 (by decide) (by decide), hu1_s.2.2.2.2.2],
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hmemP3,
        hmemB a (by intro r hr; simp at hr; subst hr; change a.toNat < 0x28000 ∨ 0x28000 + 12 * 8192 ≤ a.toNat; omega),
        hu3a, jal_getMem, hmemP2,
        hmemA a (by intro r hr; simp at hr; subst hr; change a.toNat < 0x10000 ∨ 0x10000 + 12 * 8192 ≤ a.toNat; omega),
        hu1a, jal_getMem, hmemP1]⟩

/-- Stage `[77..91]`: checks `ht_verify` boolean return status (`a0 = 1/0`) and reaches halt ECALL. -/
theorem vf_tail_spec (ok : Bool)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 77))
    (hx10 : s.getReg .x10 = if ok then 1#64 else 0#64) :
    ∃ st cyc t, st ≤ 4 ∧ cyc ≤ 4 ∧
      Steps verifyImage s st cyc t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = (if ok then 0#64 else 1#64) := by
  have hstB3 := symRun_reloc vfSymBr3 vfIndepBr3 (vfSub 77 1 vfBlkBr3 rfl (by decide)) s hpc
    (by simp [Result.obligs, vfSymBr3.res, Oblig.all])
  set u1 := vfSymBr3.res.st.toState s
    (vfSymBr3.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 77)) - 0x1000#64)) with hu1
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx10 ⊢
    have hu1_pc : u1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
      rw [hu1, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, hx10]; decide
    obtain ⟨t, hstF, hft, ht5, ht10⟩ := vf_failHalt_spec u1 hu1_pc
    exact ⟨vfSymBr3.res.steps + 2, vfSymBr3.res.cycles + 2, t,
      by simp [vfSymBr3.res], by simp [vfSymBr3.res], hstB3.trans hstF, hft, ht5, ht10⟩
  · simp only [↓reduceIte] at hx10 ⊢
    have hu1_pc : u1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by
      rw [hu1, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, hx10]; decide
    have hstJ := symRun_reloc vfSymJOk vfIndepJOk (vfSub 78 1 vfBlkJOk rfl (by decide)) u1 hu1_pc
      (by simp [Result.obligs, vfSymJOk.res, Oblig.all])
    set u2 := vfSymJOk.res.st.toState u1
      (vfSymJOk.res.pc.eval u1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 78)) - 0x1000#64)) with hu2
    have hu2_pc : u2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 86) := by
      rw [hu2, SymState.toState_pc]; simp only [vfSymJOk.res, E.eval]; decide
    have hstOk := symRun_reloc vfSymOk vfIndepOk (vfSub 86 2 vfBlkOk rfl (by decide)) u2 hu2_pc
      (by simp [Result.obligs, vfSymOk.res, Oblig.all])
    set t := vfSymOk.res.st.toState u2
      (vfSymOk.res.pc.eval u2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 86)) - 0x1000#64)) with ht
    have ht_pc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 88) := by
      rw [ht, SymState.toState_pc]; simp only [vfSymOk.res, E.eval]; decide
    exact ⟨vfSymBr3.res.steps + vfSymJOk.res.steps + vfSymOk.res.steps,
      vfSymBr3.res.cycles + vfSymJOk.res.cycles + vfSymOk.res.cycles, t,
      by simp [vfSymBr3.res, vfSymJOk.res, vfSymOk.res],
      by simp [vfSymBr3.res, vfSymJOk.res, vfSymOk.res],
      (hstB3.trans hstJ).trans hstOk,
      by rw [CodeAt.fetch_at codeAt_VF_vf_start 88 0x00000073#32 rfl t ht_pc, decode_ecall],
      by rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval],
      by rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfStartStages
