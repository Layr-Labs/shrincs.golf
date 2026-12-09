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

private theorem htVerifyChainsM_bounded (ly tree lf s1a s1b chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig) :
    ∀ rem c off acc, AllQueriesBounded (htVerifyChainsM ly tree lf s1a s1b chainOff wdigs p rem c off acc) := by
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
                cases r3 <;> exact trivial

theorem authTopRem_fit {rem carry : Nat}
    (hrem : rem < AUTH_TOP_HI_RADIX * 2 ^ 104) (hcarry : carry < HMSG_T_MSG) :
    rem * HMSG_T_MSG + carry < 2 ^ 128 := by
  have hrem1 : rem + 1 ≤ 48 * 2 ^ 104 := hrem
  have hmul : (rem + 1) * 94420 ≤ 48 * 2 ^ 104 * 94420 := Nat.mul_le_mul_right 94420 hrem1
  have h1 : rem * 94420 + carry < (rem + 1) * 94420 := by
    rw [Nat.add_mul, Nat.one_mul]; unfold HMSG_T_MSG at hcarry; omega
  have hcoef : 48 * 94420 ≤ 2 ^ 24 := by decide
  have h2 : 48 * 2 ^ 104 * 94420 ≤ 2 ^ 24 * 2 ^ 104 := by
    rw [show 48 * 2 ^ 104 * 94420 = (48 * 94420) * 2 ^ 104 by ring]
    exact Nat.mul_le_mul_right _ hcoef
  have h128 : 2 ^ 24 * 2 ^ 104 = 2 ^ 128 := by rw [← pow_add]
  unfold HMSG_T_MSG; omega

theorem pkRootOf_eq_iff (raw : BitVec 256) (pk : PublicKey) :
    (raw.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ raw.extractLsb' 64 64 = pk.extractLsb' 64 64) ↔
      pkRootOf raw = pk := by
  constructor
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
      simpa [pkRootOf, hi, h64] using this
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      simpa [pkRootOf, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
  · intro heq
    subst heq
    constructor <;> (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [pkRootOf, hi, show 64 + i < 128 by omega])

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
            | some (_, finalRaw) => pure (pkRootOf finalRaw == pk)) =
    (htVerifyIdealM gd p authTop bgsL bgsR >>= fun r =>
      pure (match r with | none => false | some finalRaw => pkRootOf finalRaw == pk)) := by
  unfold htVerifyIdealM
  simp only [bind_assoc]
  congr 1; funext r0; rcases r0 with _ | ⟨⟨l0, r0n⟩, _⟩
  · simp
  · simp only [bind_assoc]; congr 1; funext r1; rcases r1 with _ | ⟨⟨l1, r1n⟩, _⟩
    · simp
    · simp only [bind_assoc]; congr 1; funext r2; rcases r2 with _ | ⟨⟨l2, r2n⟩, _⟩
      · simp
      · simp only [bind_assoc]; congr 1; funext r3; rcases r3 with _ | ⟨_, finalRaw⟩ <;> simp

/-! ============================================================================
    SECTION 2: `CODE_vf_start` Symbolic Basic Blocks & Stage Lemmas
    ============================================================================ -/

theorem vfSub (off len : Nat) (blk : List (BitVec 32))
    (hblk : blk = sliceCode CODE_vf_start off len) (hlen : off + len ≤ CODE_vf_start.length) :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * off)) blk := by
  rw [hblk]; exact CodeAt.sub codeAt_VF_vf_start off len hlen

def vfBlkBr1       : List (BitVec 32) := sliceCode CODE_vf_start 1 1
def vfBlkHMsg      : List (BitVec 32) := sliceCode CODE_vf_start 2 22
def vfBlkBr2       : List (BitVec 32) := sliceCode CODE_vf_start 26 1
def vfBlkPreDec    : List (BitVec 32) := sliceCode CODE_vf_start 27 2
def vfBlkAuthTop   : List (BitVec 32) := sliceCode CODE_vf_start 30 17
def vfBlkAuthTopSt : List (BitVec 32) := sliceCode CODE_vf_start 47 5
def vfBlkDpPrepA   : List (BitVec 32) := sliceCode CODE_vf_start 53 10
def vfBlkDpPrepB   : List (BitVec 32) := sliceCode CODE_vf_start 64 4
def vfBlkHtPrep    : List (BitVec 32) := sliceCode CODE_vf_start 70 6
def vfBlkBr3       : List (BitVec 32) := sliceCode CODE_vf_start 77 1
def vfBlkPkCmp0    : List (BitVec 32) := sliceCode CODE_vf_start 78 5
def vfBlkPkCmp1    : List (BitVec 32) := sliceCode CODE_vf_start 83 3
def vfBlkOk        : List (BitVec 32) := sliceCode CODE_vf_start 86 2
def vfBlkFail      : List (BitVec 32) := sliceCode CODE_vf_start 89 2

shrincs_block vfSymBr1       := symRun {} vfBlkBr1       0x1000#64 4
shrincs_block vfSymHMsg      := symRun {} vfBlkHMsg      0x1000#64 26
shrincs_block vfSymBr2       := symRun {} vfBlkBr2       0x1000#64 4
shrincs_block vfSymPreDec    := symRun {} vfBlkPreDec    0x1000#64 4
shrincs_block vfSymAuthTop   := symRun {} vfBlkAuthTop   0x1000#64 20
shrincs_block vfSymAuthTopSt := symRun {} vfBlkAuthTopSt 0x1000#64 8
shrincs_block vfSymDpPrepA   := symRun {} vfBlkDpPrepA   0x1000#64 14
shrincs_block vfSymDpPrepB   := symRun {} vfBlkDpPrepB   0x1000#64 8
shrincs_block vfSymHtPrep    := symRun {} vfBlkHtPrep    0x1000#64 10
shrincs_block vfSymBr3       := symRun {} vfBlkBr3       0x1000#64 4
shrincs_block vfSymPkCmp0    := symRun {} vfBlkPkCmp0    0x1000#64 8
shrincs_block vfSymPkCmp1    := symRun {} vfBlkPkCmp1    0x1000#64 6
shrincs_block vfSymOk        := symRun {} vfBlkOk        0x1000#64 4
shrincs_block vfSymFail      := symRun {} vfBlkFail      0x1000#64 4

theorem vfIndepBr1       : allPcIndep vfBlkBr1       = true := rfl
theorem vfIndepHMsg      : allPcIndep vfBlkHMsg      = true := rfl
theorem vfIndepBr2       : allPcIndep vfBlkBr2       = true := rfl
theorem vfIndepPreDec    : allPcIndep vfBlkPreDec    = true := rfl
theorem vfIndepAuthTop   : allPcIndep vfBlkAuthTop   = true := rfl
theorem vfIndepAuthTopSt : allPcIndep vfBlkAuthTopSt = true := rfl
theorem vfIndepDpPrepA   : allPcIndep vfBlkDpPrepA   = true := rfl
theorem vfIndepDpPrepB   : allPcIndep vfBlkDpPrepB   = true := rfl
theorem vfIndepHtPrep    : allPcIndep vfBlkHtPrep    = true := rfl
theorem vfIndepBr3       : allPcIndep vfBlkBr3       = true := rfl
theorem vfIndepPkCmp0    : allPcIndep vfBlkPkCmp0    = true := rfl
theorem vfIndepPkCmp1    : allPcIndep vfBlkPkCmp1    = true := rfl
theorem vfIndepOk        : allPcIndep vfBlkOk        = true := rfl
theorem vfIndepFail      : allPcIndep vfBlkFail      = true := rfl

theorem vfMemNilBr1     : vfSymBr1.res.st.mem     = [] := rfl
theorem vfMemNilBr2     : vfSymBr2.res.st.mem     = [] := rfl
theorem vfMemNilPreDec  : vfSymPreDec.res.st.mem  = [] := rfl
theorem vfMemNilAuthTop : vfSymAuthTop.res.st.mem = [] := rfl
theorem vfMemNilDpPrepA : vfSymDpPrepA.res.st.mem = [] := rfl
theorem vfMemNilDpPrepB : vfSymDpPrepB.res.st.mem = [] := rfl
theorem vfMemNilHtPrep  : vfSymHtPrep.res.st.mem  = [] := rfl
theorem vfMemNilBr3     : vfSymBr3.res.st.mem     = [] := rfl
theorem vfMemNilPkCmp0  : vfSymPkCmp0.res.st.mem  = [] := rfl
theorem vfMemNilPkCmp1  : vfSymPkCmp1.res.st.mem  = [] := rfl
theorem vfMemNilOk      : vfSymOk.res.st.mem      = [] := rfl
theorem vfMemNilFail    : vfSymFail.res.st.mem    = [] := rfl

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

/-- The top sibling is compared with its own radix `68 * 2^120`. -/
private theorem authTop_ult {V : Nat} (hV : V < 2 ^ 128) :
    (BitVec.ofNat 64 (V / 2 ^ 64) >>> 56).ult 68#64 = true ↔ V < MERKLE_RADIX authTopExtra := by
  rw [show MERKLE_RADIX authTopExtra = 68 * 2 ^ 120 from rfl, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega),
    show (68#64 : Word).toNat = 68 from rfl, decide_eq_true_eq]
  omega

/-- Stage `[30..51]`: reconstructs `authTop` from `(p.authTopRem, carryMsg)` and stores at `ADDR_AUTH_TOP`. -/
theorem vf_authTop_spec (p : ParsedSig) (carryMsg : Nat) (hcarry : carryMsg < HMSG_T_MSG)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30))
    (hro : RodataAt s) (hsig : SigInMem s p) (hx8 : s.getReg .x8 = BitVec.ofNat 64 carryMsg) :
    match authTopReconstruct p.authTopRem carryMsg with
    | none =>
        ∃ st cyc t, st ≤ 17 ∧ cyc ≤ 30 ∧ Steps verifyImage s st cyc t ∧
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89)
    | some authTop =>
        ∃ st cyc t, st ≤ 22 ∧ cyc ≤ 35 ∧ Steps verifyImage s st cyc t ∧
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 52) ∧
          NodeAt t ADDR_AUTH_TOP authTop ∧
          t.getReg .x2 = s.getReg .x2 ∧
          MemEqOutside [(0x1340, 0x1358)] s t := by
  have hst1 := symRun_reloc vfSymAuthTop vfIndepAuthTop (vfSub 30 17 vfBlkAuthTop rfl (by decide)) s hpc
    (by simp [Result.obligs, vfSymAuthTop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
  set u1 := vfSymAuthTop.res.st.toState s
    (vfSymAuthTop.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] s u1 :=
    SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil vfMemNilAuthTop s _
  have hremLo : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.topRemLo
  have hremHi : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.topRemHi
  have hTmsg : s.getMem 16775472#64 = BitVec.ofNat 64 HMSG_T_MSG := hro.hmsgConsts.2.2.2.2.2.2.1
  have hfit := authTopRem_fit hsig.enc.2.1 hcarry
  have hm := u128_mul_add_merkle (rem := p.authTopRem) (T := HMSG_T_MSG) (carry := carryMsg)
    (by decide) (by unfold HMSG_T_MSG at hcarry; omega) hfit
  dsimp only at hm
  set lo : Word := BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + BitVec.ofNat 64 carryMsg
  set cr : Word := if lo.ult (BitVec.ofNat 64 carryMsg) = true then 1 else 0
  set hi : Word := rv64_mulhu (BitVec.ofNat 64 (p.authTopRem % 2 ^ 64)) (BitVec.ofNat 64 HMSG_T_MSG) +
    BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) * BitVec.ofNat 64 HMSG_T_MSG + cr
  have hu1_29 : u1.getReg .x29 = lo := by
    simp only [hu1, SymState.toState_getReg, vfSymAuthTop.res, RegFile.get, E.eval, BinOp.eval,
      hremLo, hTmsg, hx8, lo]
  have hu1_30 : u1.getReg .x30 = hi := by
    simp only [hu1, SymState.toState_getReg, vfSymAuthTop.res, RegFile.get, E.eval, BinOp.eval,
      hremLo, hremHi, hTmsg, hx8, hi, cr, lo, BitVec.ult]
  have hcmp : (hi >>> 56).ult 68#64 = true ↔ p.authTopRem * HMSG_T_MSG + carryMsg < MERKLE_RADIX authTopExtra := by
    rw [hm.2.1]; exact authTop_ult hfit
  unfold authTopReconstruct
  dsimp only
  by_cases hlt : p.authTopRem * HMSG_T_MSG + carryMsg < MERKLE_RADIX authTopExtra
  · rw [if_pos hlt]
    have hult_true : (hi >>> 56).ult 68#64 = true := hcmp.mpr hlt
    have hu1_pc : u1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 47) := by
      rw [hu1, SymState.toState_pc]
      simp only [vfSymAuthTop.res, E.eval, BinOp.eval, CmpOp.eval, hremLo, hremHi, hTmsg, hx8,
        show (56#64 : Word).toNat % 64 = 56 from rfl]
      change (if !((hi >>> 56).ult 68#64) then _ else _) + _ = _
      rw [hult_true]; decide
    have hst2 := symRun_reloc vfSymAuthTopSt vfIndepAuthTopSt (vfSub 47 5 vfBlkAuthTopSt rfl (by decide)) u1 hu1_pc
      (by simp [Result.obligs, vfSymAuthTopSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
    set u2 := vfSymAuthTopSt.res.st.toState u1
      (vfSymAuthTopSt.res.pc.eval u1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hu2
    have hreg2 : RegsPreserved [.x5] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hparts := hm.2.2.2 (lt_of_lt_of_le hlt (merkleRadix_le _))
    refine ⟨vfSymAuthTop.res.steps + vfSymAuthTopSt.res.steps,
      vfSymAuthTop.res.cycles + vfSymAuthTopSt.res.cycles, u2,
      by simp [vfSymAuthTop.res, vfSymAuthTopSt.res],
      by simp [vfSymAuthTop.res, vfSymAuthTopSt.res],
      hst1.trans hst2,
      by rw [hu2, SymState.toState_pc]; simp only [vfSymAuthTopSt.res, E.eval]; decide,
      ⟨by rw [hu2, SymState.toState_getMem]
          simp only [vfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hu1_29, hparts.1,
            show (4928#64 : Word) ≠ 4944#64 by decide, show (4928#64 : Word) ≠ 4936#64 by decide, ↓reduceIte],
       by rw [hu2, SymState.toState_getMem]
          simp only [vfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hu1_30, hparts.2.1,
            show (4936#64 : Word) ≠ 4944#64 by decide, show (4928#64 : Word) + 8#64 = 4936#64 from rfl, ↓reduceIte],
       by rw [hu2, SymState.toState_getMem]
          simp only [vfSymAuthTopSt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_AUTH_TOP, hparts.2.2,
            show (4928#64 : Word) + 16#64 = 4944#64 from rfl, ↓reduceIte]⟩,
      by rw [hreg2 .x2 (by decide), hreg1 .x2 (by decide)],
      fun a ha => by
        have h0 := ha _ List.mem_cons_self
        rw [hu2, SymState.toState_getMem, memEval_eq_of_ne u1 _ a (by
          intro kv hkv; simp only [vfSymAuthTopSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            intro heq; have h1 := congrArg BitVec.toNat heq
            simp only [Addr.eval, E.eval, BinOp.eval] at h1
            first | (change a.toNat = 0x1340 at h1; omega)
                  | (change a.toNat = 0x1348 at h1; omega)
                  | (change a.toNat = 0x1350 at h1; omega))), hmem1]⟩
  · rw [if_neg hlt]
    have hult_false : (hi >>> 56).ult 68#64 = false := by
      cases hc : (hi >>> 56).ult 68#64
      · rfl
      · exact False.elim (hlt (hcmp.mp hc))
    have hu1_pc : u1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
      rw [hu1, SymState.toState_pc]
      simp only [vfSymAuthTop.res, E.eval, BinOp.eval, CmpOp.eval, hremLo, hremHi, hTmsg, hx8,
        show (56#64 : Word).toNat % 64 = 56 from rfl]
      change (if !((hi >>> 56).ult 68#64) then _ else _) + _ = _
      rw [hult_false]; decide
    exact ⟨vfSymAuthTop.res.steps, vfSymAuthTop.res.cycles, u1,
      by simp [vfSymAuthTop.res], by simp [vfSymAuthTop.res], hst1, hu1_pc⟩

/-- Stage `[53..75]`: saves `(bgsL, bgsR)`, builds `DP0_A`, `DP0_B`, `CUM_A`, and restores `(bgsL, bgsR)`. -/
theorem vf_dpAndCumA_spec (bgsL bgsR : Node)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 53))
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hspLo : 0x50000 ≤ (s.getReg .x2).toNat)
    (hspHi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hzero : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0#64)
    (hx10 : s.getReg .x10 = nodeLo0 bgsL) (hx11 : s.getReg .x11 = nodeLo1 bgsL)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL))
    (hx13 : s.getReg .x13 = nodeLo0 bgsR) (hx14 : s.getReg .x14 = nodeLo1 bgsR)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR)) :
    let sp := s.getReg .x2
    ∃ st cyc t, st ≤ 70100 ∧ cyc ≤ 82050 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 76) ∧
      Dp0InMem t ADDR_DP0_A 11 43 398 ∧
      Dp0InMem t ADDR_DP0_B 11 66 516 ∧
      CumAInMem t ∧
      t.getReg .x2 = sp ∧
      t.getReg .x10 = nodeLo0 bgsL ∧ t.getReg .x11 = nodeLo1 bgsL ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit bgsL) ∧
      t.getReg .x13 = nodeLo0 bgsR ∧ t.getReg .x14 = nodeLo1 bgsR ∧
      t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit bgsR) ∧
      MemEqOutside [(0x10000, 0x41900), (sp.toNat - 32, sp.toNat)] s t := by
  intro sp
  change sp.toNat % 8 = 0 at hsp8
  change 0x50000 ≤ sp.toNat at hspLo
  change sp.toNat ≤ RODATA_LO at hspHi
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
  obtain ⟨u2, stA, cycA, hstA_le, hcycA_le, hstA, hu2_pc, hdpA2, hregA, hmemA, hlastA8, hlastA16⟩ :=
    buildDp0Only_spec codeAt_VF_build_dp0_only (tblBase := ADDR_DP0_A) (by decide) (by decide)
      11 43 398 (by decide) (by decide) (by decide) (by decide) (by decide) u1a
      (by change u1.pc + _ = _; rw [hu1_pc]; decide)
      (fun a h1 h2 => by rw [hu1a, jal_getMem, hmemP1]; exact hzero a (by change 0x10000 ≤ a.toNat at h1; omega) (by change a.toNat < 0x10000 + 12 * 8192 at h2; omega))
      (fun h => absurd h (by decide))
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
  obtain ⟨u4, stB, cycB, hstB_le, hcycB_le, hstB, hu4_pc, hdpB4, hregB, hmemB, _, _⟩ :=
    buildDp0Only_spec codeAt_VF_build_dp0_only (tblBase := ADDR_DP0_B) (by decide) (by decide)
      11 66 516 (by decide) (by decide) (by decide) (by decide) (by decide) u3a
      (by change u3.pc + _ = _; rw [hu3_pc]; decide)
      (fun a h1 h2 => by
        rw [hu3a, jal_getMem, hmemP2,
          hmemA a (by intro r hr; simp at hr; subst hr; right; change 0x28000 ≤ a.toNat at h1; change 0x10000 + 12 * 8192 ≤ a.toNat; omega),
          hu1a, jal_getMem, hmemP1]
        exact hzero a (by change 0x28000 ≤ a.toNat at h1; omega) (by change a.toNat < 0x28000 + 12 * 8192 at h2; omega))
      (fun _ => ⟨by decide, by rw [hu3a, jal_getMem, hmemP2]; exact hlastA8, by rw [hu3a, jal_getMem, hmemP2]; exact hlastA16⟩)
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval, ADDR_DP0_B])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval])
      (by rw [hu3a, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, vfSymDpPrepB.res, RegFile.get, E.eval])
  have hstB_bd : stB ≤ 31600 := le_trans hstB_le dp0RowsCost_B_st
  have hcycB_bd : cycB ≤ 31600 := le_trans hcycB_le dp0RowsCost_B_cyc
  have hu4_pc' : u4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 69) := by
    rw [hu4_pc, hu3a, jal_getReg_x1, hu3_pc]; decide
  have hdpA4 : Dp0InMem u4 ADDR_DP0_A 11 43 398 :=
    hdpA2.of_memEqOutside (ranges := [(0x28000, 0x40000)])
      (fun a ha => by rw [hmemB a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)), hu3a, jal_getMem, hmemP2])
      (by decide) (by decide) (by decide) (by intro r hr; simp at hr; subst hr; right; decide)
  have hfjC : fetch verifyImage u4 = some (.base (.JAL .x1 1568#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 69 0x620000ef#32 rfl u4 hu4_pc']; rfl
  have hstJC := Steps.of_jal_ra hfjC
  set u4a := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 1568#21) with hu4a
  have hu4a_2 : u4a.getReg .x2 = sp := by
    rw [hu4a, jal_getReg_ne _ _ _ (by decide), hregB .x2 (by decide), hu3a, jal_getReg_ne _ _ _ (by decide),
      hregP2 .x2 (by decide), hregA .x2 (by decide), hu1a, jal_getReg_ne _ _ _ (by decide), hregP1 .x2 (by decide)]
  obtain ⟨u5, hstC, hu5_pc, hcum5, hregC, hmemC⟩ :=
    buildCumA_spec codeAt_VF_build_cum_a codeAt_VF_build_cum_a_c2 u4a
      (by change u4.pc + _ = _; rw [hu4_pc']; decide)
      (hdpA4.of_memEqOutside (ranges := []) (fun _ _ => rfl) (by decide) (by decide) (by decide) (by intro _ h; cases h))
      (by rw [hu4a_2]; exact hsp8) (by rw [hu4a_2]; exact hspLo) (by rw [hu4a_2]; exact hspHi)
  rw [hu4a_2] at hmemC
  have hu5_pc' : u5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70) := by
    rw [hu5_pc, hu4a, jal_getReg_x1, hu4_pc']; decide
  have hstP3 := symRun_reloc vfSymHtPrep vfIndepHtPrep (vfSub 70 6 vfBlkHtPrep rfl (by decide)) u5 hu5_pc'
    (by simp [Result.obligs, vfSymHtPrep.res, Oblig.all])
  set t := vfSymHtPrep.res.st.toState u5
    (vfSymHtPrep.res.pc.eval u5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with ht
  have hregP3 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] u5 t := SymState.regsPreserved (by decide) u5 _
  have hmemP3 : ∀ a, t.getMem a = u5.getMem a := SymState.memEq_of_nil vfMemNilHtPrep u5 _
  have hsaved : ∀ r, r ∉ (.x1 :: wotsDpClob) → r ∉ ([.x10, .x11, .x12, .x13] : List Reg) →
      u5.getReg r = u1.getReg r := fun r hr1 hr2 => by
    have hne1 : r ≠ .x1 := fun h => hr1 (by simp [h])
    have hrw : r ∉ wotsDpClob := fun h => hr1 (by simp [h])
    rw [hregC r hrw, hu4a, jal_getReg_ne _ _ _ hne1, hregB r hrw, hu3a, jal_getReg_ne _ _ _ hne1,
      hregP2 r hr2, hregA r hrw, hu1a, jal_getReg_ne _ _ _ hne1]
  have htot := ((((((hstP1.trans hstJA).trans hstA).trans hstP2).trans hstJB).trans hstB).trans hstJC).trans (hstC.trans hstP3)
  refine ⟨_, _, t,
    by simp [vfSymDpPrepA.res, vfSymDpPrepB.res, vfSymHtPrep.res]; omega,
    by simp [vfSymDpPrepA.res, vfSymDpPrepB.res, vfSymHtPrep.res]; omega,
    htot,
    by rw [ht, SymState.toState_pc]; simp only [vfSymHtPrep.res, E.eval]; decide,
    hdpA4.of_memEqOutside (ranges := [(0x40000, 0x41900), (sp.toNat - 32, sp.toNat)])
      (fun a ha => by rw [hmemP3, hmemC a ha, hu4a, jal_getMem]) (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl
          · right; decide
          · right; change 0x10000 + 12 * 8192 ≤ _; omega),
    hdpB4.of_memEqOutside (ranges := [(0x40000, 0x41900), (sp.toNat - 32, sp.toNat)])
      (fun a ha => by rw [hmemP3, hmemC a ha, hu4a, jal_getMem]) (by decide) (by decide) (by decide)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl
          · right; decide
          · right; change 0x28000 + 12 * 8192 ≤ _; omega),
    hcum5.of_memEqOutside (ranges := []) (fun a _ => hmemP3 a) (by intro _ h; cases h),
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
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hmemP3, hmemC a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega), hu4a, jal_getMem,
        hmemB a (by intro r hr; simp at hr; subst hr; change a.toNat < 0x28000 ∨ 0x28000 + 12 * 8192 ≤ a.toNat; omega),
        hu3a, jal_getMem, hmemP2,
        hmemA a (by intro r hr; simp at hr; subst hr; change a.toNat < 0x10000 ∨ 0x10000 + 12 * 8192 ≤ a.toNat; omega),
        hu1a, jal_getMem, hmemP1]⟩

/-- Stage `[77..91]`: checks `ht_verify` return status, compares low 128 bits of `ADDR_HOUT` with `pk`, and reaches halt ECALL. -/
theorem vf_tail_spec (pk : PublicKey) (res : Option (BitVec 256))
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 77))
    (hpk0 : s.getMem 0x20#64 = pk.extractLsb' 0 64)
    (hpk8 : s.getMem 0x28#64 = pk.extractLsb' 64 64)
    (hres : match res with
      | none => s.getReg .x10 = 0#64
      | some finalRaw =>
          s.getReg .x10 = 1#64 ∧
          s.getMem ADDR_HOUT = finalRaw.extractLsb' 0 64 ∧
          s.getMem (ADDR_HOUT + 8#64) = finalRaw.extractLsb' 64 64) :
    let ok := match res with | none => false | some finalRaw => pkRootOf finalRaw == pk
    ∃ st cyc t, st ≤ 11 ∧ cyc ≤ 11 ∧
      Steps verifyImage s st cyc t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = (if ok then 0#64 else 1#64) := by
  intro ok
  have hstB3 := symRun_reloc vfSymBr3 vfIndepBr3 (vfSub 77 1 vfBlkBr3 rfl (by decide)) s hpc
    (by simp [Result.obligs, vfSymBr3.res, Oblig.all])
  set u1 := vfSymBr3.res.st.toState s
    (vfSymBr3.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 77)) - 0x1000#64)) with hu1
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil vfMemNilBr3 s _
  cases res with
  | none =>
    have hu1_pc : u1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
      rw [hu1, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, hres]; decide
    obtain ⟨t, hstF, hft, ht5, ht10⟩ := vf_failHalt_spec u1 hu1_pc
    exact ⟨vfSymBr3.res.steps + 2, vfSymBr3.res.cycles + 2, t,
      by simp [vfSymBr3.res], by simp [vfSymBr3.res], hstB3.trans hstF, hft, ht5, ht10⟩
  | some finalRaw =>
    obtain ⟨hx10, hw0, hw1⟩ := hres
    have hu1_pc : u1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by
      rw [hu1, SymState.toState_pc]; simp only [vfSymBr3.res, E.eval, CmpOp.eval, hx10]; decide
    have hstC0 := symRun_reloc vfSymPkCmp0 vfIndepPkCmp0 (vfSub 78 5 vfBlkPkCmp0 rfl (by decide)) u1 hu1_pc
      (by simp [Result.obligs, vfSymPkCmp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval])
    set u2 := vfSymPkCmp0.res.st.toState u1
      (vfSymPkCmp0.res.pc.eval u1 + ((0x1000#64 + BitVec.ofNat 64 (4 * 78)) - 0x1000#64)) with hu2
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil vfMemNilPkCmp0 u1 _ a).trans (hmem1 a)
    have hu2_5 : u2.getReg .x5 = ADDR_HOUT := by
      simp only [hu2, SymState.toState_getReg, vfSymPkCmp0.res, RegFile.get, E.eval, BinOp.eval, ADDR_HOUT]
    have h4160 : u1.getMem 4160#64 = finalRaw.extractLsb' 0 64 := (hmem1 4160#64).trans hw0
    have h32 : u1.getMem 32#64 = pk.extractLsb' 0 64 := (hmem1 32#64).trans hpk0
    by_cases heq0 : finalRaw.extractLsb' 0 64 = pk.extractLsb' 0 64
    · have hu2_pc : u2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 83) := by
        rw [hu2, SymState.toState_pc]
        simp only [vfSymPkCmp0.res, E.eval, BinOp.eval, CmpOp.eval, bne, h4160, h32, heq0, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        decide
      have hstC1 := symRun_reloc vfSymPkCmp1 vfIndepPkCmp1 (vfSub 83 3 vfBlkPkCmp1 rfl (by decide)) u2 hu2_pc
        (by simp [Result.obligs, vfSymPkCmp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu2_5, ADDR_HOUT]; decide)
      set u3 := vfSymPkCmp1.res.st.toState u2
        (vfSymPkCmp1.res.pc.eval u2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 83)) - 0x1000#64)) with hu3
      have h4168 : u2.getMem (ADDR_HOUT + 8#64) = finalRaw.extractLsb' 64 64 := (hmem2 _).trans hw1
      have h40 : u2.getMem 40#64 = pk.extractLsb' 64 64 := (hmem2 40#64).trans hpk8
      by_cases heq1 : finalRaw.extractLsb' 64 64 = pk.extractLsb' 64 64
      · have hok : ok = true := by
          simp only [ok, beq_iff_eq]; exact (pkRootOf_eq_iff finalRaw pk).mp ⟨heq0, heq1⟩
        have hu3_pc : u3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 86) := by
          rw [hu3, SymState.toState_pc]
          simp only [vfSymPkCmp1.res, E.eval, BinOp.eval, CmpOp.eval, bne, hu2_5,
            show signExtend12 8#12 = 8#64 from rfl, h4168, h40, heq1, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          decide
        have hstOk := symRun_reloc vfSymOk vfIndepOk (vfSub 86 2 vfBlkOk rfl (by decide)) u3 hu3_pc
          (by simp [Result.obligs, vfSymOk.res, Oblig.all])
        set t := vfSymOk.res.st.toState u3
          (vfSymOk.res.pc.eval u3 + ((0x1000#64 + BitVec.ofNat 64 (4 * 86)) - 0x1000#64)) with ht
        have ht_pc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 88) := by
          rw [ht, SymState.toState_pc]; simp only [vfSymOk.res, E.eval]; decide
        refine ⟨_, _, t,
          by simp [vfSymBr3.res, vfSymPkCmp0.res, vfSymPkCmp1.res, vfSymOk.res],
          by simp [vfSymBr3.res, vfSymPkCmp0.res, vfSymPkCmp1.res, vfSymOk.res],
          ((hstB3.trans hstC0).trans hstC1).trans hstOk,
          by rw [CodeAt.fetch_at codeAt_VF_vf_start 88 0x00000073#32 rfl t ht_pc, decode_ecall],
          by rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval],
          by rw [hok]; rw [ht, SymState.toState_getReg]; simp [vfSymOk.res, RegFile.get, E.eval]⟩
      · have hok : ok = false := by
          simp only [ok, beq_eq_false_iff_ne]
          intro h; exact heq1 ((pkRootOf_eq_iff finalRaw pk).mpr h).2
        have hne1 : (finalRaw.extractLsb' 64 64 == pk.extractLsb' 64 64) = false := beq_false_of_ne heq1
        have hu3_pc : u3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
          rw [hu3, SymState.toState_pc]
          simp only [vfSymPkCmp1.res, E.eval, BinOp.eval, CmpOp.eval, bne, hu2_5,
            show signExtend12 8#12 = 8#64 from rfl, h4168, h40, hne1, Bool.not_false, ↓reduceIte]
          decide
        obtain ⟨t, hstF, hft, ht5, ht10⟩ := vf_failHalt_spec u3 hu3_pc
        refine ⟨_, _, t,
          by simp [vfSymBr3.res, vfSymPkCmp0.res, vfSymPkCmp1.res],
          by simp [vfSymBr3.res, vfSymPkCmp0.res, vfSymPkCmp1.res],
          ((hstB3.trans hstC0).trans hstC1).trans hstF, hft, ht5, by rw [hok]; exact ht10⟩
    · have hok : ok = false := by
        simp only [ok, beq_eq_false_iff_ne]
        intro h; exact heq0 ((pkRootOf_eq_iff finalRaw pk).mpr h).1
      have hne0 : (finalRaw.extractLsb' 0 64 == pk.extractLsb' 0 64) = false := beq_false_of_ne heq0
      have hu2_pc : u2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
        rw [hu2, SymState.toState_pc]
        simp only [vfSymPkCmp0.res, E.eval, BinOp.eval, CmpOp.eval, bne, h4160, h32, hne0, Bool.not_false, ↓reduceIte]
        decide
      obtain ⟨t, hstF, hft, ht5, ht10⟩ := vf_failHalt_spec u2 hu2_pc
      refine ⟨_, _, t,
        by simp [vfSymBr3.res, vfSymPkCmp0.res],
        by simp [vfSymBr3.res, vfSymPkCmp0.res],
        (hstB3.trans hstC0).trans hstF, hft, ht5, by rw [hok]; exact ht10⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfStartStages
