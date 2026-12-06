import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
import ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
import ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
import ShrincsGolfCandidate.Cubic3S.Machine.FtsVerify
import ShrincsGolfCandidate.Cubic3S.Machine.VerTree

/-!
# `Cubic3S` Verify End-to-End Machine Refinement (`VerifyProof.lean`)

Connects `VR_CODE_start` (`100` insns at `0x1000#64` in `verifyImage`) to `Scheme.verifyIdeal`:
1. `ftsVerifyLocal_eq_ftsVerifyM` and `htVerTreeMLocal_eq`: exact `OracleComp` equalities bridging
   the standalone local specs of `FtsVerify` and `VerTree` to `Scheme`.
2. `vrHtLoop_spec`: inductive `SimRun` refinement of the 4-layer HT verify loop (`ver_ht_loop`)
   against `Scheme.verifyHtLoop`, with universal step/cycle/block bounds across both early failure
   and full completion paths.
3. `vrStart_spec` & `verify_execSim`: exact end-to-end `ExecSim` of `verifyImage` against
   `Scheme.verifyIdeal` for arbitrary `(msg, pk, sig)` and arbitrary oracle `h`, with:
   - `e.cycles ≤ 570200 = 200 * S_BYTES`
   - `e.compressions ≤ 2332` (`5024 * 2332 ≤ 4121 * 2851`)
   - `(if e.exit = .success then some () else none) = out`
   - `e.compressions = blks`
4. Top-level certificate obligations:
   - `verify_cycles_le` (`Submission.VerificationCycles submission 570200`)
   - `verify_compressions_le` (`Submission.VerificationCompressionLimit submission`)
   - `verify_cycles_lt` (`cycles < CYCLE_LIMIT` for `Submission.Termination`)
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
open ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
open ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
open ShrincsGolfCandidate.Cubic3S.Machine.FtsVerify
open ShrincsGolfCandidate.Cubic3S.Machine.VerTree
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof

/-! ============================================================================
    SECTION 1: Exact `OracleComp` Bridges (`FtsVerify` & `VerTree` → `Scheme`)
    ============================================================================ -/

private theorem ftsGuardChainM_local_eq (pos s j who idx : Nat) (isTermLeaf : Bool) :
    ∀ start steps nd,
      FtsVerify.ftsGuardChainM pos s j who idx isTermLeaf start steps nd =
      Scheme.ftsGuardChainM pos s j who idx isTermLeaf start steps nd := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; rfl
  | succ steps ih =>
    intro nd
    simp only [FtsVerify.ftsGuardChainM, Scheme.ftsGuardChainM]
    congr 1; funext ans
    exact ih (start + 1) _

private theorem ftsVerifyMidGo_local_eq (gd : HMsgOut) (p : ParsedSig) :
    ∀ rem cur,
      FtsVerify.ftsVerifyMidLocal gd.pos.val gd.path53.toNat gd.midRanks p rem cur =
      Scheme.ftsVerifyMidGo gd p rem cur := by
  intro rem
  induction rem with
  | zero => intro _; rfl
  | succ rem ih =>
    intro cur
    simp only [FtsVerify.ftsVerifyMidLocal, Scheme.ftsVerifyMidGo]
    rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext cur2
    rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext sib2
    simp only [pure_bind]
    apply congrArg (Bind.bind _); funext ans2
    rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext cur1
    rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext sib1
    apply congrArg (Bind.bind _); funext ans1
    rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext cur0
    rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext sib0
    apply congrArg (Bind.bind _); funext ans0
    exact ih _

theorem ftsVerifyLocal_eq_ftsVerifyM (gd : HMsgOut) (p : ParsedSig) :
    FtsVerify.ftsVerifyLocal gd.pos.val gd.path53.toNat gd.midRanks gd.termRank p =
    Scheme.ftsVerifyM gd p := by
  unfold FtsVerify.ftsVerifyLocal Scheme.ftsVerifyM
  dsimp only
  rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext gtop
  apply congrArg (Bind.bind _); funext ansL
  rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext cur1
  rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext sib1
  apply congrArg (Bind.bind _); funext ans1
  rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext cur0
  rw [ftsGuardChainM_local_eq]; apply congrArg (Bind.bind _); funext sib0
  apply congrArg (Bind.bind _); funext ans0
  rw [ftsVerifyMidGo_local_eq]
  rfl

private theorem wotsChainMLocal_eq (l tree leaf ci : Nat) :
    ∀ start steps nd,
      VerTree.wotsChainMLocal l tree leaf ci start steps nd =
      Scheme.wotsChainM l tree leaf ci start steps nd := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; rfl
  | succ steps ih =>
    intro nd
    simp only [VerTree.wotsChainMLocal, Scheme.wotsChainM]
    congr 1; funext ans
    exact ih (start + 1) _

private theorem verifyWotsChainsGoLocal_eq (l tree leaf : Nat) (d : WotsDigits l)
    (s1 : Node) (oths : List Node) (i1 : Nat) :
    ∀ rem ci acc,
      VerTree.verifyWotsChainsGoLocal l tree leaf d s1 oths i1 rem ci acc =
      Scheme.verifyWotsChainsGo l tree leaf d s1 oths i1 rem ci acc := by
  intro rem
  induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro ci acc
    simp only [VerTree.verifyWotsChainsGoLocal, Scheme.verifyWotsChainsGo, wotsChainMLocal_eq]
    congr 1; funext top
    exact ih (ci + 1) _

private theorem verifyLeafMLocal_eq (l tree leaf : Nat) (d : WotsDigits l)
    (s1 : Node) (oths : List Node) :
    VerTree.verifyLeafMLocal l tree leaf d s1 oths =
    Scheme.verifyLeafM l tree leaf d s1 oths := by
  simp only [VerTree.verifyLeafMLocal, Scheme.verifyLeafM]
  have hi1 : VerTree.wotsStep1IdxLocal l d = Scheme.wotsStep1Idx l d := rfl
  rw [hi1, verifyWotsChainsGoLocal_eq]
  rfl

private theorem verifyAuthGoLocal_eq (l tree : Nat) (p : ParsedSig) :
    ∀ rem k idx cur,
      VerTree.verifyAuthGoLocal l tree p rem k idx cur =
      Scheme.verifyAuthGo l tree p rem k idx cur := by
  intro rem
  induction rem with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro k idx cur
    simp only [VerTree.verifyAuthGoLocal, Scheme.verifyAuthGo]
    have hab : VerTree.htMerkleBaseLocal l = htMerkleBase l := by
      unfold VerTree.htMerkleBaseLocal htMerkleBase; rfl
    rw [hab]
    by_cases h1 : l < 3 ∧ rem = 0
    · simp only [h1, and_true, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      apply congrArg (Bind.bind _); funext ans
      by_cases h2 : l = 3 ∧ rem = 0
      · simp only [h2, and_true, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
        exact ih (k + 1) (idx / 2) _

theorem htVerTreeMLocal_eq (l tree leaf : Nat) (d : WotsDigits l) (p : ParsedSig) :
    VerTree.htVerTreeMLocal l tree leaf d p =
    (do
      let s1 := if h : l < STEP1_SLOTS then p.step1 ⟨l, h⟩ else 0
      let leafNd ← Scheme.verifyLeafM l tree leaf d s1 (Scheme.htOthersOf p l)
      Scheme.verifyAuthGo l tree p (htHeight l) 0 leaf leafNd) := by
  unfold VerTree.htVerTreeMLocal
  have hoth : VerTree.htOthersOfLocal p l = Scheme.htOthersOf p l := by
    unfold VerTree.htOthersOfLocal Scheme.htOthersOf VerTree.htChainBaseLocal htChainBase; rfl
  dsimp only
  rw [hoth, verifyLeafMLocal_eq]
  apply congrArg (Bind.bind _); funext leafNd
  exact verifyAuthGoLocal_eq l tree p (htHeight l) 0 leaf leafNd

/-! ============================================================================
    SECTION 2: Literal `VR_CODE_start` Words & Symbolic Blocks
    ============================================================================ -/

private def vrStartWords : List (BitVec 32) :=
  [ 0x3d8000ef#32, 0x18051063#32, 0x0b100513#32, 0x2cc000ef#32,
    0x000012b7#32, 0x00100313#32, 0x0062b023#32, 0x00e2b423#32,
    0x00f2b823#32, 0x03003303#32, 0x0062bc23#32, 0x03803303#32,
    0x0262b023#32, 0x04003303#32, 0x0262b423#32, 0x04803303#32,
    0x0262b823#32, 0x0202bc23#32, 0x00028513#32, 0x04000593#32,
    0x00001637#32, 0x24060613#32, 0x00000293#32, 0x00000073#32,
    0x648000ef#32, 0x12050063#32, 0x6b4000ef#32, 0x019000ef#32,
    0x00000193#32, 0x00619293#32, 0x01000337#32, 0xf0030313#32,
    0x006282b3#32, 0x0282d303#32, 0x00100393#32, 0x006393b3#32,
    0xfff38393#32, 0x00727933#32, 0x006254b3#32, 0x00319293#32,
    0x00001337#32, 0x34030313#32, 0x006282b3#32, 0x0002b383#32,
    0x00001337#32, 0x38030313#32, 0x00033e03#32, 0x00833e83#32,
    0x01033f03#32, 0x02033703#32, 0x02833783#32, 0x03033803#32,
    0x00a00293#32, 0x00819f93#32, 0x01f2e2b3#32, 0x00c91f93#32,
    0x01f2e2b3#32, 0x01839f93#32, 0x01f2e2b3#32, 0x030f1f93#32,
    0x01f2e2b3#32, 0x03181f93#32, 0x01f2e2b3#32, 0x00001337#32,
    0x00533023#32, 0x00933423#32, 0x01c33823#32, 0x01d33c23#32,
    0x02e33023#32, 0x02f33423#32, 0x02033823#32, 0x02033c23#32,
    0x00030513#32, 0x04000593#32, 0x00001637#32, 0x20060613#32,
    0x00000293#32, 0x00000073#32, 0x00018513#32, 0x654000ef#32,
    0x04050263#32, 0x391000ef#32, 0x00048213#32, 0x00118193#32,
    0x00400293#32, 0xf251e0e3#32, 0x000012b7#32, 0x20028293#32,
    0x0002b303#32, 0x00003383#32, 0x00731e63#32, 0x0082b303#32,
    0x00803383#32, 0x00731863#32, 0x00100293#32, 0x00000513#32,
    0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32 ]

set_option maxRecDepth 200000 in
private theorem vrStartWords_eq : VR_CODE_start = vrStartWords := rfl

private theorem codeAt_vrStart : CodeAt verifyImage VR_PC_start vrStartWords :=
  vrStartWords_eq ▸ codeAt_VR_start

private def vrBlkBr1    : List (BitVec 32) := (vrStartWords.drop 1).take 1
private def vrBlkLi177  : List (BitVec 32) := (vrStartWords.drop 2).take 1
private def vrBlkHmsg   : List (BitVec 32) := (vrStartWords.drop 4).take 19
private def vrBlkBr25   : List (BitVec 32) := (vrStartWords.drop 25).take 1
private def vrBlkLiGp0  : List (BitVec 32) := (vrStartWords.drop 28).take 1
private def vrBlkHt0    : List (BitVec 32) := (vrStartWords.drop 29).take 4
private def vrBlkHt1    : List (BitVec 32) := (vrStartWords.drop 34).take 10
private def vrBlkHt2    : List (BitVec 32) := (vrStartWords.drop 44).take 33
private def vrBlkMvA0   : List (BitVec 32) := (vrStartWords.drop 78).take 1
private def vrBlkBr80   : List (BitVec 32) := (vrStartWords.drop 80).take 1
private def vrBlkHtPost : List (BitVec 32) := (vrStartWords.drop 82).take 4
private def vrBlkPk0    : List (BitVec 32) := (vrStartWords.drop 86).take 5
private def vrBlkPk1    : List (BitVec 32) := (vrStartWords.drop 91).take 3
private def vrBlkOk     : List (BitVec 32) := (vrStartWords.drop 94).take 2
private def vrBlkFail   : List (BitVec 32) := (vrStartWords.drop 97).take 2

shrincs_block vrSymBr1    := symRun {} vrBlkBr1    0x1004#64 4
shrincs_block vrSymLi177  := symRun {} vrBlkLi177  0x1008#64 4
shrincs_block vrSymHmsg   := symRun {} vrBlkHmsg   0x1010#64 24
shrincs_block vrSymBr25   := symRun {} vrBlkBr25   0x1064#64 4
shrincs_block vrSymLiGp0  := symRun {} vrBlkLiGp0  0x1070#64 4
shrincs_block vrSymHt0    := symRun {} vrBlkHt0    0x1074#64 8
shrincs_block vrSymHt1    := symRun {} vrBlkHt1    0x1088#64 14
shrincs_block vrSymHt2    := symRun {} vrBlkHt2    0x10b0#64 40
shrincs_block vrSymMvA0   := symRun {} vrBlkMvA0   0x1138#64 4
shrincs_block vrSymBr80   := symRun {} vrBlkBr80   0x1140#64 4
shrincs_block vrSymHtPost := symRun {} vrBlkHtPost 0x1148#64 8
shrincs_block vrSymPk0    := symRun {} vrBlkPk0    0x1158#64 8
shrincs_block vrSymPk1    := symRun {} vrBlkPk1    0x116c#64 6
shrincs_block vrSymOk     := symRun {} vrBlkOk     0x1178#64 4
shrincs_block vrSymFail   := symRun {} vrBlkFail   0x1184#64 4

private theorem vrMemNil_Br1    : vrSymBr1.res.st.mem    = [] := rfl
private theorem vrMemNil_Li177  : vrSymLi177.res.st.mem  = [] := rfl
private theorem vrMemNil_Br25   : vrSymBr25.res.st.mem   = [] := rfl
private theorem vrMemNil_LiGp0  : vrSymLiGp0.res.st.mem  = [] := rfl
private theorem vrMemNil_Ht0    : vrSymHt0.res.st.mem    = [] := rfl
private theorem vrMemNil_Ht1    : vrSymHt1.res.st.mem    = [] := rfl
private theorem vrMemNil_MvA0   : vrSymMvA0.res.st.mem   = [] := rfl
private theorem vrMemNil_Br80   : vrSymBr80.res.st.mem   = [] := rfl
private theorem vrMemNil_HtPost : vrSymHtPost.res.st.mem = [] := rfl
private theorem vrMemNil_Pk0    : vrSymPk0.res.st.mem    = [] := rfl
private theorem vrMemNil_Pk1    : vrSymPk1.res.st.mem    = [] := rfl
private theorem vrMemNil_Ok     : vrSymOk.res.st.mem     = [] := rfl
private theorem vrMemNil_Fail   : vrSymFail.res.st.mem   = [] := rfl


private theorem vrPres_Ht0 :
    regFilePreserved [.x5, .x6] vrSymHt0.res.st.regs = true := rfl
private theorem vrPres_Ht1 :
    regFilePreserved [.x5, .x6, .x7, .x9, .x18] vrSymHt1.res.st.regs = true := rfl
private theorem vrPres_Ht2 :
    regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30, .x31]
      vrSymHt2.res.st.regs = true := rfl
private theorem vrPres_MvA0 :
    regFilePreserved [.x10] vrSymMvA0.res.st.regs = true := rfl
private theorem vrPres_Br80 :
    regFilePreserved [] vrSymBr80.res.st.regs = true := rfl
private theorem vrPres_HtPost :
    regFilePreserved [.x3, .x4, .x5] vrSymHtPost.res.st.regs = true := rfl

private theorem vr_sub (lo len : Nat) (hle : lo + len ≤ 100) :
    CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * lo)) ((vrStartWords.drop lo).take len) :=
  CodeAt.sub codeAt_vrStart lo len hle

private theorem vr_code_at (lo len : Nat) (hle : lo + len ≤ 100) (pc : Word) (blk : List (BitVec 32))
    (hpc : pc = 0x1000#64 + BitVec.ofNat 64 (4 * lo)) (hblk : blk = (vrStartWords.drop lo).take len) :
    CodeAt verifyImage pc blk :=
  hpc ▸ hblk ▸ vr_sub lo len hle

private theorem narrAddr_toNat (idx : Nat) (hidx : idx < 180) :
    (narrAddr idx).toNat = 0x2000 + 32 * idx := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [narrAddr, BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt (by omega : 0x2000 + 32 * idx < 18446744073709551616)]

private theorem writeHash_memEqOutside (s : MachineState) (ans : BitVec 256) (dst : Word)
    (h12 : s.getReg .x12 = dst) (hbd : dst.toNat + 32 ≤ MEMORY_BYTES) :
    MemEqOutside [(dst.toNat, dst.toNat + 32)] s (writeHash s ans) := by
  intro a ha
  have hdisj := ha (dst.toNat, dst.toNat + 32) List.mem_cons_self
  have hne : ∀ off : Nat, off ≤ 24 → a ≠ dst + BitVec.ofNat 64 off := by
    intro off hoff heq
    have hto := congrArg BitVec.toNat heq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64,
      Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hbd; omega : dst.toNat + off < 18446744073709551616)] at hto
    omega
  exact writeHash_getMem_ne s ans a
    (by rw [h12]; simpa [BitVec.add_zero] using hne 0 (by decide))
    (by rw [h12]; exact hne 8 (by decide))
    (by rw [h12]; exact hne 16 (by decide))
    (by rw [h12]; exact hne 24 (by decide))

private theorem vr_fetch_ecall (idx : Nat) (hw : vrStartWords[idx]? = some 0x00000073#32)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_vrStart idx 0x00000073#32 hw s hpc]; rfl

private theorem vr_jal_at (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : vrStartWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    Steps verifyImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) :=
  Steps.of_jal_ra (by rw [CodeAt.fetch_at codeAt_vrStart idx w hw s hpc, hd])

/-! ============================================================================
    SECTION 3: Input Buffer & State Predicates (`MsgAt`, `PkAt`, `InitialState`)
    ============================================================================ -/

def MsgAt (s : MachineState) (msg : Message) : Prop :=
  s.getMem ADDR_MSG = msgWord msg 0 ∧
  s.getMem (ADDR_MSG + 8#64) = msgWord msg 1 ∧
  s.getMem (ADDR_MSG + 16#64) = msgWord msg 2 ∧
  s.getMem (ADDR_MSG + 24#64) = msgWord msg 3

def PkAt (s : MachineState) (pk : PublicKey) : Prop :=
  s.getMem ADDR_PK = pk.extractLsb' 0 64 ∧
  s.getMem (ADDR_PK + 8#64) = pk.extractLsb' 64 64

private theorem getMem_eq_of_bytes' (s : MachineState) (a : Word) (w : Word)
    (hal : a.toNat % 8 = 0) (hbd : a.toNat + 8 < 2 ^ 64)
    (hb : ∀ k < 8, s.getByte (a + BitVec.ofNat 64 k) = w.extractLsb' (8 * k) 8) :
    s.getMem a = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 8 < 8 := by omega
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  have h1 := getByte_aligned_eq s a hal 0 (i / 8) hk (by omega)
  have haEq : BitVec.ofNat 64 (a.toNat + (8 * 0 + i / 8)) = a + BitVec.ofNat 64 (i / 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haEq, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h1
  have h2 := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h1.symm.trans (hb (i / 8) hk))
  rw [extractByte_getLsbD, BitVec.getLsbD_extractLsb'] at h2
  simp only [hm, decide_true, Bool.true_and, show i / 8 * 8 + i % 8 = i by omega,
    show 8 * (i / 8) + i % 8 = i by omega] at h2
  exact h2

private theorem getByte_writeBytesAsWords_disj (s : MachineState) (base : Word) (bs : List Byte)
    (hba : base.toNat % 8 = 0) (hbd : base.toNat + bs.length ≤ MEMORY_BYTES)
    (a : Word) (ha : a.toNat < base.toNat ∨ base.toNat + ((bs.length + 7) / 8) * 8 ≤ a.toNat) :
    (s.writeBytesAsWords base bs).getByte a = s.getByte a := by
  have hmem : MemEqOutside [(base.toNat, base.toNat + ((bs.length + 7) / 8) * 8)] s (s.writeBytesAsWords base bs) := by
    intro w hw
    have hdisj := hw (base.toNat, base.toNat + ((bs.length + 7) / 8) * 8) List.mem_cons_self
    exact getMem_writeBytesAsWords_ne s base bs w fun k hk heq => by
      have h1 := congrArg BitVec.toNat heq
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64,
        Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hbd; omega : 8 * k < 18446744073709551616),
        Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hbd; omega : base.toNat + 8 * k < 18446744073709551616)] at h1
      omega
  exact hmem.getByte (fun r hr => by simp at hr; subst hr; exact ⟨hba, by omega⟩) a
    (fun r hr => by simp at hr; subst hr; exact ha)

private theorem pc_writeBytesAsWords_vr (s : MachineState) (addr : Word) (bs : List Byte) :
    (s.writeBytesAsWords addr bs).pc = s.pc :=
  KeygenProof.pc_writeBytesAsWords s addr bs

private theorem initialState_verify_props (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    let s0 := initialState submission .verify (msg, pk, sig)
    s0.pc = VR_PC_start ∧
    s0.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
    RoDataAt s0 ∧
    MsgAt s0 msg ∧
    PkAt s0 pk ∧
    readBuffer s0 LAYOUT_SIG S_BYTES = sig := by
  intro s0
  have hdb : Riscv.dataBase verifyImage = RODATA_LO := by
    simp [Riscv.dataBase, verifyImage, roData_length, RODATA_LO, MEMORY_BYTES]
  have hlenMsg : (bytes msg).length = 32 := by simp [bytes]
  have hlenPk  : (bytes pk).length = 16 := by simp [bytes]
  have hlenSig : (bytes sig).length = S_BYTES := by simp [bytes]
  set sD := Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 RODATA_LO) roData
  set sM := sD.writeBytesAsWords ADDR_MSG (bytes msg)
  set sP := sM.writeBytesAsWords ADDR_PK (bytes pk)
  set sS := sP.writeBytesAsWords ADDR_SIG (bytes sig)
  have hs0Eq : s0 = sS.setReg .x2 (BitVec.ofNat 64 RODATA_LO) := by
    change ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) roData
      |>.writeBytesAsWords ADDR_MSG (bytes msg)
      |>.writeBytesAsWords ADDR_PK (bytes pk)
      |>.writeBytesAsWords ADDR_SIG (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage))) = _
    rw [hdb]
  have hroD : RoDataAt sD := RoDataAt.of_writeBytesAsWords Riscv.initialMachine
  have hroM : RoDataAt sM := RoDataAt.writeBytesAsWords_below hroD ADDR_MSG (bytes msg)
    (by rw [hlenMsg]; simp [ADDR_MSG, RODATA_LO])
  have hroP : RoDataAt sP := RoDataAt.writeBytesAsWords_below hroM ADDR_PK (bytes pk)
    (by rw [hlenPk]; simp [ADDR_PK, RODATA_LO])
  have hroS : RoDataAt sS := RoDataAt.writeBytesAsWords_below hroP ADDR_SIG (bytes sig)
    (by rw [hlenSig]; simp [ADDR_SIG, S_BYTES, RODATA_LO])
  have hMsgByte : ∀ j < 32, s0.getByte (ADDR_MSG + BitVec.ofNat 64 j) = msg.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hs0Eq, MachineState.getByte, MachineState.getMem_setReg]
    change sS.getByte (ADDR_MSG + BitVec.ofNat 64 j) = _
    have haToNat : (ADDR_MSG + BitVec.ofNat 64 j).toNat = 0x30 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_MSG]; omega
    rw [getByte_writeBytesAsWords_disj sP ADDR_SIG (bytes sig) (by decide)
          (by rw [hlenSig]; simp [ADDR_SIG, S_BYTES, MEMORY_BYTES]) _ (by left; rw [haToNat]; simp [ADDR_SIG]; omega),
        getByte_writeBytesAsWords_disj sM ADDR_PK (bytes pk) (by decide)
          (by rw [hlenPk]; simp [ADDR_PK, MEMORY_BYTES]) _ (by right; rw [haToNat, hlenPk]; simp [ADDR_PK]; omega),
        getByte_writeBytesAsWords_eq sD ADDR_MSG (bytes msg) (by decide)
          (by rw [hlenMsg]; simp [ADDR_MSG, MEMORY_BYTES]) j (by omega)]
    simp [bytes]
  have hPkByte : ∀ j < 16, s0.getByte (ADDR_PK + BitVec.ofNat 64 j) = pk.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hs0Eq, MachineState.getByte, MachineState.getMem_setReg]
    change sS.getByte (ADDR_PK + BitVec.ofNat 64 j) = _
    have haToNat : (ADDR_PK + BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_PK]; omega
    rw [getByte_writeBytesAsWords_disj sP ADDR_SIG (bytes sig) (by decide)
          (by rw [hlenSig]; simp [ADDR_SIG, S_BYTES, MEMORY_BYTES]) _ (by left; rw [haToNat]; simp [ADDR_SIG]; omega),
        getByte_writeBytesAsWords_eq sM ADDR_PK (bytes pk) (by decide)
          (by rw [hlenPk]; simp [ADDR_PK, MEMORY_BYTES]) j (by omega)]
    simp [bytes]
  have hSigByte : ∀ j < S_BYTES, s0.getByte (ADDR_SIG + BitVec.ofNat 64 j) = sig.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hs0Eq, MachineState.getByte, MachineState.getMem_setReg]
    change sS.getByte (ADDR_SIG + BitVec.ofNat 64 j) = _
    rw [getByte_writeBytesAsWords_eq sP ADDR_SIG (bytes sig) (by decide)
          (by rw [hlenSig]; simp [ADDR_SIG, S_BYTES, MEMORY_BYTES]) j (by omega)]
    simp [bytes]
  have hpc0 : s0.pc = VR_PC_start := by
    rw [hs0Eq]; change sS.pc = VR_PC_start
    simp only [sS, sP, sM, sD, pc_writeBytesAsWords_vr]; rfl
  refine ⟨hpc0, by rw [hs0Eq, MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ Reg.x0)],
    by rw [hs0Eq]; exact hroS.setReg .x2 _, ?_, ?_, ?_⟩
  · -- MsgAt
    have hmk : ∀ q < 4, s0.getMem (ADDR_MSG + BitVec.ofNat 64 (8 * q)) = msgWord msg q := by
      intro q hq
      apply getMem_eq_of_bytes' s0 (ADDR_MSG + BitVec.ofNat 64 (8 * q)) (msgWord msg q)
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_MSG]
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_MSG]; omega
      · intro k hk
        have ha : (ADDR_MSG + BitVec.ofNat 64 (8 * q)) + BitVec.ofNat 64 k =
            ADDR_MSG + BitVec.ofNat 64 (8 * q + k) := by
          apply BitVec.eq_of_toNat_eq; simp [ADDR_MSG, BitVec.toNat_add]; omega
        rw [ha, hMsgByte (8 * q + k) (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [msgWord, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega,
          show 64 * q + (8 * k + i) = 8 * (8 * q + k) + i by omega]
    exact ⟨by simpa [BitVec.add_zero] using hmk 0 (by decide),
      hmk 1 (by decide), hmk 2 (by decide), hmk 3 (by decide)⟩
  · -- PkAt
    refine ⟨?_, ?_⟩
    · apply getMem_eq_of_bytes' s0 ADDR_PK _ (by decide) (by decide)
      intro k hk; rw [hPkByte k (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega]
    · apply getMem_eq_of_bytes' s0 (ADDR_PK + 8#64) _ (by decide) (by decide)
      intro k hk
      have ha : (ADDR_PK + 8#64) + BitVec.ofNat 64 k = ADDR_PK + BitVec.ofNat 64 (8 + k) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_PK, BitVec.toNat_add]
      rw [ha, hPkByte (8 + k) (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega,
        show 64 + (8 * k + i) = 8 * (8 + k) + i by omega]
  · -- readBuffer s0 LAYOUT_SIG S_BYTES = sig
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [readBuffer_getLsbD s0 LAYOUT_SIG S_BYTES i hi]
    have hj : i / 8 < S_BYTES := by omega
    have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
    have ha : BitVec.ofNat 64 (LAYOUT_SIG + i / 8) = ADDR_SIG + BitVec.ofNat 64 (i / 8) := by
      apply BitVec.eq_of_toNat_eq; simp [LAYOUT_SIG, ADDR_SIG, BitVec.toNat_add, S_BYTES]
    rw [ha, hSigByte (i / 8) hj, BitVec.getLsbD_extractLsb']
    simp [hm, show 8 * (i / 8) + i % 8 = i by omega]

/-! ============================================================================
    SECTION 4: Failure & Success Halt Helpers + `ver_ht_loop` Refinement
    ============================================================================ -/

private theorem vr_fail_steps (s : MachineState) (hpc : s.pc = VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps verifyImage s 2 2 t ∧
      t.pc = 0x118c#64 ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hst := symRun_sound vrSymFail (vr_code_at 97 2 (by decide) _ _ rfl rfl) s (by simpa [VR_PC_ver_fail] using hpc) trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s) with ht
  have htpc : t.pc = 0x118c#64 := by simp only [ht, SymState.toState_pc, vrSymFail.res, E.eval]
  refine ⟨t, Steps.of_eq hst rfl rfl, htpc,
    vr_fetch_ecall 99 rfl t (by simpa using htpc),
    by simp only [ht, SymState.toState_getReg, vrSymFail.res, RegFile.get, E.eval],
    by simp only [ht, SymState.toState_getReg, vrSymFail.res, RegFile.get, E.eval]⟩

private theorem htMaxCtr_lt_pow24 (l : Fin D_LAYERS) : htMaxCtr l.val < 2 ^ 24 := by
  fin_cases l <;> decide

private theorem htBitOffset_add_height (l : Nat) (hl : l < 4) :
    htBitOffset l + htHeight l ≤ 37 := by
  rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with rfl | rfl | rfl | rfl <;> decide

private theorem htBitOffset_succ (l : Nat) (hl : l < 3) :
    htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  rcases show l = 0 ∨ l = 1 ∨ l = 2 by omega with rfl | rfl | rfl <;> decide

private def htLayerMaxSteps (l : Nat) : Nat :=
  60 * htL l + 28 * htV l + 80 * htHeight l + 750

private def htLayerMaxCycles (l : Nat) : Nat :=
  let hAuth := if l < 3 then htHeight l - 1 else htHeight l
  64 * htL l + 30 * htV l + 92 * htHeight l + 960 +
    (1 + htV l + 6 + hAuth) * ORACLE_QUERY_RISCV_CYCLES

private def htLayerMaxBlocks (l : Nat) : Nat :=
  let hAuth := if l < 3 then htHeight l - 1 else htHeight l
  1 + htV l + 6 + hAuth

private def htLoopMaxSteps : Nat → Nat
  | 0 => 0
  | rem + 1 => htLayerMaxSteps (4 - (rem + 1)) + htLoopMaxSteps rem

private def htLoopMaxCycles : Nat → Nat
  | 0 => 0
  | rem + 1 => htLayerMaxCycles (4 - (rem + 1)) + htLoopMaxCycles rem

private def htLoopMaxBlocks : Nat → Nat
  | 0 => 0
  | rem + 1 => htLayerMaxBlocks (4 - (rem + 1)) + htLoopMaxBlocks rem

private theorem htParamH_addr (l : Nat) (hl : l < 4) :
    ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + signExtend12 0x28#12 =
    RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 40) := by
  rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with rfl | rfl | rfl | rfl <;> decide

private theorem htCtr_addr (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 l <<< 3) + 0x1340#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l) := by
  rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with rfl | rfl | rfl | rfl <;> decide

private theorem w0_hwots_eq (l leaf ctr : Nat) (cL cR : Node)
    (hl : l < 4) (hleaf : leaf < 2 ^ 12) (hctr : ctr < 2 ^ 24) :
    ((((0xa#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
       (BitVec.ofNat 64 ctr <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit cL) <<< 48)) |||
       (BitVec.ofNat 64 (nodeHiBit cR) <<< 49) =
    BitVec.ofNat 64 (TAG_H_WOTS + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24 +
      nodeHiBit cL * 2 ^ 48 + nodeHiBit cR * 2 ^ 49) := by
  have hbL : nodeHiBit cL < 2 := by unfold nodeHiBit; split_ifs <;> omega
  have hbR : nodeHiBit cR < 2 := by unfold nodeHiBit; split_ifs <;> omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    show TAG_H_WOTS = 10 from rfl, hi, decide_true, Bool.true_and]
  have htest : ∀ n k, (n * 2 ^ k).testBit i = (decide (k ≤ i) && n.testBit (i - k)) := by
    intro n k
    by_cases hki : k ≤ i
    · simp only [hki, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
      conv_lhs => rw [show i = (i - k) + k by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
    · simp only [hki, decide_false, Bool.false_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h2 : 2 ^ (i + 1) ∣ n * 2 ^ k := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) n
      rcases h2 with ⟨q, hq⟩
      rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity),
        Nat.and_comm 1 (2 * q), Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
  -- Split bitwise by disjoint bit ranges: [0..8), [8..12), [12..24), [24..48), [48..49), [49..50), [50..64)
  have h10 : ∀ k ≥ 8, (10 : Nat).testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 10 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) hk))
  have hl_hi : ∀ k ≥ 4, l.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : l < 2 ^ 4) (Nat.pow_le_pow_right (by decide) hk))
  have hlf_hi : ∀ k ≥ 12, leaf.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hleaf (Nat.pow_le_pow_right (by decide) hk))
  have hct_hi : ∀ k ≥ 24, ctr.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hctr (Nat.pow_le_pow_right (by decide) hk))
  have hbL_hi : ∀ k ≥ 1, (nodeHiBit cL).testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hbL : nodeHiBit cL < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk))
  have hbR_hi : ∀ k ≥ 1, (nodeHiBit cR).testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hbR : nodeHiBit cR < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk))
  have hsum : 10 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24 + nodeHiBit cL * 2 ^ 48 + nodeHiBit cR * 2 ^ 49 =
      ((((10 ||| (l * 2 ^ 8)) ||| (leaf * 2 ^ 12)) ||| (ctr * 2 ^ 24)) ||| (nodeHiBit cL * 2 ^ 48)) |||
        (nodeHiBit cR * 2 ^ 49) := by
    have hadd_or : ∀ a b k, a < 2 ^ k → a + b * 2 ^ k = a ||| (b * 2 ^ k) := by
      intro a b k ha
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_or]
      by_cases hjk : j < k
      · have hb0 : (b * 2 ^ k).testBit j = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have h2 : 2 ^ (j + 1) ∣ b * 2 ^ k := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) b
          rcases h2 with ⟨q, hq⟩
          rw [hq, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity),
            Nat.and_comm 1 (2 * q), Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
        rw [hb0, Bool.or_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ j), Nat.mul_assoc (2 ^ j),
          Nat.add_mul_div_left _ _ (by positivity), Nat.and_comm 1 _, Nat.and_comm 1 (a / 2 ^ j),
          Nat.and_one_is_mod, Nat.and_one_is_mod, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc 2,
          Nat.add_mul_mod_self_left]
      · have hle : k ≤ j := by omega
        have ha0 : a.testBit j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
        rw [ha0, Bool.false_or, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add,
          Nat.mul_div_cancel _ (by positivity)]
    have h1 := hadd_or 10 l 8 (by decide)
    have h2 := hadd_or (10 + l * 2 ^ 8) leaf 12 (by omega)
    have h3 := hadd_or (10 + l * 2 ^ 8 + leaf * 2 ^ 12) ctr 24 (by omega)
    have h4 := hadd_or (10 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24) (nodeHiBit cL) 48 (by omega)
    have h5 := hadd_or (10 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24 + nodeHiBit cL * 2 ^ 48) (nodeHiBit cR) 49 (by omega)
    rw [h5, h4, h3, h2, h1]
  rw [hsum]
  simp only [Nat.testBit_or, htest, show ¬(i < 8) ↔ 8 ≤ i from Nat.not_lt,
    show ¬(i < 12) ↔ 12 ≤ i from Nat.not_lt, show ¬(i < 24) ↔ 24 ≤ i from Nat.not_lt,
    show ¬(i < 48) ↔ 48 ≤ i from Nat.not_lt, show ¬(i < 49) ↔ 49 ≤ i from Nat.not_lt]
  have hnot : ∀ k, (!decide (i < k)) = decide (k ≤ i) := fun k => by
    by_cases h : i < k <;> simp [h, show k ≤ i ↔ ¬i < k by omega]
  simp only [hnot, show i - 8 < 64 by omega, show i - 12 < 64 by omega,
    show i - 24 < 64 by omega, show i - 48 < 64 by omega, show i - 49 < 64 by omega,
    decide_true, Bool.true_and]

private theorem vrHtLoop_spec (p : ParsedSig) (hEnc : Encodable p) (pk : PublicKey) :
    ∀ rem (hrem : rem ≤ 4) (remPos : Nat) (cur : Node × Node) (s : MachineState),
      rem ≥ 1 →
      remPos < 2 ^ (37 - htBitOffset (4 - rem)) →
      s.pc = VR_PC_ver_ht_loop →
      s.getReg .x2 = BitVec.ofNat 64 RODATA_LO →
      s.getReg .x3 = BitVec.ofNat 64 (4 - rem) →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      RoDataAt s →
      PkAt s pk →
      CtrsAt s p.ctrsHt →
      HtNarrAt s p →
      ChildAt s cur.1 cur.2 →
      SimRun verifyImage s (verifyHtLoop p rem remPos cur) (htLoopMaxSteps rem)
        (fun t out c =>
          c.steps ≤ htLoopMaxSteps rem ∧
          c.cycles ≤ htLoopMaxCycles rem ∧
          c.blocks ≤ htLoopMaxBlocks rem ∧
          (match out with
           | none => t.pc = VR_PC_ver_fail
           | some rawTop => t.pc = 0x1158#64 ∧ HoutRawAt t rawTop ∧ PkAt t pk)) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hge; omega
  | succ rem ih =>
    intro hrem remPos cur s _ hpos hpc hsp hgp htp hro hpk hctrs hna hch
    set l := 4 - (rem + 1) with hlDef
    have hl : l < 4 := by omega
    have hlD : l < D_LAYERS := hl
    set hlH := htHeight l with hhlH
    have hhlPos : 1 ≤ hlH := by
      rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with h | h | h | h <;> (rw [hhlH, h]; decide)
    have hhlLe10 : hlH ≤ 10 := by
      rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with h | h | h | h <;> (rw [hhlH, h]; decide)
    have hpos64 : remPos < 2 ^ 64 := lt_of_lt_of_le hpos (Nat.pow_le_pow_right (by decide) (by omega))
    set leaf := remPos % 2 ^ hlH with hleafDef
    set tree := remPos / 2 ^ hlH with htreeDef
    have hleafLt : leaf < 2 ^ 12 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hctrVal := hEnc.1 ⟨l, hlD⟩
    have hctr24 : p.ctrsHt ⟨l, hlD⟩ < 2 ^ 24 := lt_trans hctrVal (htMaxCtr_lt_pow24 ⟨l, hlD⟩)
    -- 1. `vrBlkHt0` (`[29..33)`) -> `lhu x6, 40(x5)` (`idx 33`) -> `vrBlkHt1` (`[34..44)`) -> `vrBlkHt2` (`[44..77)`)
    have hst0 := symRun_sound vrSymHt0 (vr_code_at 29 4 (by decide) _ _ rfl rfl) s (by simpa [VR_PC_ver_ht_loop] using hpc) trivial
    set u0 := vrSymHt0.res.st.toState s (vrSymHt0.res.pc.eval s) with hu0
    have hu0pc : u0.pc = 0x1084#64 := by simp only [hu0, SymState.toState_pc, vrSymHt0.res, E.eval]
    have hreg0 : RegsPreserved [.x5, .x6] s u0 := SymState.regsPreserved vrPres_Ht0 s _
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNil_Ht0 s _
    have hu0_5 : u0.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 := by
      simp only [hu0, SymState.toState_getReg, vrSymHt0.res, RegFile.get, E.eval, BinOp.eval, hgp,
        show (6#64 : Word).toNat % 64 = 6 from rfl]
    have hlhuAddr : u0.getReg .x5 + signExtend12 0x28#12 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 40) := by
      rw [hu0_5]; exact htParamH_addr l hl
    have hlhuValid : accessValid (u0.getReg .x5 + signExtend12 0x28#12) 2 = true := by
      rw [hlhuAddr]; apply accessValid_of_nat
      · rw [roData_addr_toNat (400 + 64 * l + 40) (by unfold RODATA_LEN; omega)]
        simp only [RODATA_LO, MEMORY_BYTES]; omega
      · rw [roData_addr_toNat (400 + 64 * l + 40) (by unfold RODATA_LEN; omega)]
        simp only [RODATA_LO]; omega
    have hstLhu := Steps.of_lhu (rd := .x6) (rs1 := .x5) (off := 0x28#12)
      (by rw [CodeAt.fetch_at codeAt_vrStart 33 0x0282d303#32 rfl u0 (by rw [hu0pc, VR_PC_start]; rfl)]; rfl) hlhuValid
    set u1 := (u0.setReg .x6 (BitVec.zeroExtend 64 (u0.getHalfword (u0.getReg .x5 + signExtend12 0x28#12)))).setPC (u0.pc + 4#64) with hu1
    have hu1pc : u1.pc = 0x1088#64 := by rw [hu1]; change u0.pc + 4#64 = 0x1088#64; rw [hu0pc]; rfl
    have hu1_reg : ∀ r : Reg, r ≠ .x6 → u1.getReg r = u0.getReg r := fun r hr => by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0]
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 hlH := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hlhuAddr]
      have hro0 : RoDataAt u0 := fun i hi => by simp [MachineState.getByte, hmem0]; exact hro i hi
      have hrp := ro_htParams ⟨l, hlD⟩
      rw [RoDataOps.roData_getHalfword hro0 (400 + 64 * l + 40) (by omega) (by unfold RODATA_LEN; omega),
        hrp.2.2.2.2.2.1]
      apply BitVec.eq_of_toNat_eq
      have h16 : (2 : Nat) ^ 16 = 65536 := rfl
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      change ((BitVec.ofNat 16 hlH).setWidth 64).toNat = (BitVec.ofNat 64 hlH).toNat
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h16, h64,
        Nat.mod_eq_of_lt (by omega : hlH < 65536),
        Nat.mod_eq_of_lt (by omega : hlH < 18446744073709551616)]
    have hu1_3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hu1_reg .x3 (by decide)).trans ((hreg0 .x3 (by decide)).trans hgp)
    have hu1_4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hu1_reg .x4 (by decide)).trans ((hreg0 .x4 (by decide)).trans htp)
    have hobl1 : vrSymHt1.res.obligs u1 := by
      simp only [Result.obligs, vrSymHt1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu1_3, show (3#64 : Word).toNat % 64 = 3 from rfl, htCtr_addr l hl]
      apply accessValid_of_nat
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_CTRS, MEMORY_BYTES]; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_CTRS]
    have hst1 := symRun_sound vrSymHt1 (vr_code_at 34 10 (by decide) _ _ rfl rfl) u1 hu1pc hobl1
    set u2 := vrSymHt1.res.st.toState u1 (vrSymHt1.res.pc.eval u1) with hu2
    have hu2pc : u2.pc = 0x10b0#64 := by simp only [hu2, SymState.toState_pc, vrSymHt1.res, E.eval]
    have hreg1 : RegsPreserved [.x5, .x6, .x7, .x9, .x18] u1 u2 := SymState.regsPreserved vrPres_Ht1 u1 _
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil vrMemNil_Ht1 u1 _ a).trans (hmem1 a)
    have hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 l := (hreg1 .x3 (by decide)).trans hu1_3
    have hu2_7 : u2.getReg .x7 = BitVec.ofNat 64 (p.ctrsHt ⟨l, hlD⟩) := by
      simp only [hu2, SymState.toState_getReg, vrSymHt1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hu1_3, show (3#64 : Word).toNat % 64 = 3 from rfl, htCtr_addr l hl, hmem1]
      exact hctrs ⟨l, hlD⟩
    have hu2_9 : u2.getReg .x9 = BitVec.ofNat 64 tree := by
      simp only [hu2, SymState.toState_getReg, vrSymHt1.res, RegFile.get, E.eval, BinOp.eval, hu1_4, hu1_6]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hpos64, Nat.mod_eq_of_lt (by omega : hlH < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : hlH < 64), Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hpos64)]
    have hu2_18 : u2.getReg .x18 = BitVec.ofNat 64 leaf := by
      simp only [hu2, SymState.toState_getReg, vrSymHt1.res, RegFile.get, E.eval, BinOp.eval, hu1_4, hu1_6]
      have hmask : ((1#64 : Word) <<< (BitVec.ofNat 64 hlH).toNat) + 0xffffffffffffffff#64 =
          BitVec.ofNat 64 (2 ^ hlH - 1) := by
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        have h1 : (1#64 : Word).toNat = 1 := rfl
        have hneg : (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 := rfl
        have hp : 1 ≤ 2 ^ hlH := Nat.one_le_two_pow
        have hlt : 2 ^ hlH < 18446744073709551616 := by
          have : 2 ^ hlH ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hhlLe10; omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
          Nat.mod_eq_of_lt (by omega : hlH < 18446744073709551616), Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 2 ^ hlH - 1 < 18446744073709551616),
          Nat.mod_eq_sub_mod (by omega : 18446744073709551616 ≤ 2 ^ hlH + 18446744073709551615),
          Nat.mod_eq_of_lt (by omega : 2 ^ hlH + 18446744073709551615 - 18446744073709551616 < 18446744073709551616)]
        omega
      rw [show (BitVec.ofNat 64 hlH).toNat % 64 = (BitVec.ofNat 64 hlH).toNat by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.toNat_ofNat, h64, Nat.mod_eq_of_lt (by omega : hlH < 18446744073709551616)]; omega, hmask]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [hleafDef, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
    have hst2 := symRun_sound vrSymHt2 (vr_code_at 44 33 (by decide) _ _ rfl rfl) u2 hu2pc trivial
    set u3 := vrSymHt2.res.st.toState u2 (vrSymHt2.res.pc.eval u2) with hu3
    have hu3pc : u3.pc = 0x1134#64 := by simp only [hu3, SymState.toState_pc, vrSymHt2.res, E.eval]
    have hreg2 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30, .x31] u2 u3 :=
      SymState.regsPreserved vrPres_Ht2 u2 _
    have hmem23 : MemEqOutside [(0x1000, 0x1040)] u2 u3 := SymState.memEqOutside (ranges := [(0x1000, 0x1040)]) u2 _ (by
      intro kv hkv addr had
      have hdisj := had (0x1000, 0x1040) (by simp)
      simp only [vrSymHt2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; rw [heq] at hdisj; simp only [Addr.eval, E.eval] at hdisj; exact absurd hdisj (by decide)))
    have hmem03 : MemEqOutside [(0x1000, 0x1040)] s u3 := fun a ha => (hmem23 a ha).trans (hmem2 a)
    -- 2. `ecall` `H_wots` (`idx 77`)
    have hu3_5 : u3.getReg .x5 = 0#64 := by simp only [hu3, SymState.toState_getReg, vrSymHt2.res, RegFile.get, E.eval]
    have hu3_10 : u3.getReg .x10 = ADDR_HBUF := by simp only [hu3, SymState.toState_getReg, vrSymHt2.res, RegFile.get, E.eval, ADDR_HBUF]
    have hu3_11 : u3.getReg .x11 = 64#64 := by simp only [hu3, SymState.toState_getReg, vrSymHt2.res, RegFile.get, E.eval]
    have hu3_12 : u3.getReg .x12 = ADDR_HOUT := by simp only [hu3, SymState.toState_getReg, vrSymHt2.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid u3 = true :=
      hashArgumentsValid_of u3 ADDR_HBUF ADDR_HOUT 1 hu3_10 hu3_11 hu3_12 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hqEq : hashInput u3 = wireHWots l tree leaf (p.ctrsHt ⟨l, hlD⟩) cur.1 cur.2 := by
      rw [hashInput_eq_mkQuery u3 ADDR_HBUF 1 (by decide) hu3_10 hu3_11 (by decide) (by decide)]
      unfold wireHWots; apply mkQuery_congr; intro k hk
      have hget3 : ∀ a : Word, u3.getMem a = memEval u2 vrSymHt2.res.st.mem a := fun a => by
        rw [hu3, SymState.toState_getMem]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval, BinOp.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        simp only [hu2_3, hu2_7, hu2_18, hmem2,
          show (0x1390#64 : Word) = ADDR_CHILD + 16#64 from rfl,
          show (0x13b0#64 : Word) = (ADDR_CHILD + 32#64) + 16#64 from rfl,
          hch.1.2.2, hch.2.2.2,
          show (8#64 : Word).toNat % 64 = 8 from rfl,
          show (12#64 : Word).toNat % 64 = 12 from rfl,
          show (24#64 : Word).toNat % 64 = 24 from rfl,
          show (48#64 : Word).toNat % 64 = 48 from rfl,
          show (49#64 : Word).toNat % 64 = 49 from rfl]
        exact w0_hwots_eq l leaf (p.ctrsHt ⟨l, hlD⟩) cur.1 cur.2 hl hleafLt hctr24
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        exact hu2_9
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [hmem2, show (0x1380#64 : Word) = ADDR_CHILD from rfl]; exact hch.1.1
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [hmem2, show (0x1388#64 : Word) = ADDR_CHILD + 8#64 from rfl]; exact hch.1.2.1
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [hmem2, show (0x13a0#64 : Word) = ADDR_CHILD + 32#64 from rfl]; exact hch.2.1
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [hmem2, show (0x13a8#64 : Word) = (ADDR_CHILD + 32#64) + 8#64 from rfl]; exact hch.2.2.1
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rfl
      · rw [hget3]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from rfl,
          vrSymHt2.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rfl
    have hstPre : Steps verifyImage s 48 48 u3 := by
      have h0 : vrSymHt0.res.steps = 4 ∧ vrSymHt0.res.cycles = 4 := ⟨rfl, rfl⟩
      have h1 : vrSymHt1.res.steps = 10 ∧ vrSymHt1.res.cycles = 10 := ⟨rfl, rfl⟩
      have h2 : vrSymHt2.res.steps = 33 ∧ vrSymHt2.res.cycles = 33 := ⟨rfl, rfl⟩
      exact Steps.of_eq (((hst0.trans hstLhu).trans hst1).trans hst2) (by omega) (by omega)
    have hHash := SimRun.steps_then hstPre (SimRun.of_hash (vr_fetch_ecall 77 rfl u3 (by simpa using hu3pc)) hu3_5 hhv hqEq)
    -- Rewrite `verifyHtLoop p (rem + 1) remPos cur` to match `hHash.bind`
    rw [verifyHtLoop]
    dsimp only
    rw [dif_pos (show D_LAYERS - (rem + 1) < D_LAYERS by unfold D_LAYERS; omega)]
    have hsp3 : u3.getReg .x2 = BitVec.ofNat 64 RODATA_LO :=
      (hreg2 .x2 (by decide)).trans ((hreg1 .x2 (by decide)).trans ((hu1_reg .x2 (by decide)).trans ((hreg0 .x2 (by decide)).trans hsp)))
    have hu3_3 : u3.getReg .x3 = BitVec.ofNat 64 l := (hreg2 .x3 (by decide)).trans hu2_3
    have hu3_9 : u3.getReg .x9 = BitVec.ofNat 64 tree := (hreg2 .x9 (by decide)).trans hu2_9
    have hu3_18 : u3.getReg .x18 = BitVec.ofNat 64 leaf := (hreg2 .x18 (by decide)).trans hu2_18
    -- Now bind over `hwAns`
    refine (hHash.bind (m₂ := htLayerMaxSteps l - 49 + htLoopMaxSteps rem)
      (P₂ := fun _ _ _ t out c =>
        c.steps ≤ htLayerMaxSteps l - 49 + htLoopMaxSteps rem ∧
        c.cycles ≤ htLayerMaxCycles l - (48 + ORACLE_QUERY_RISCV_CYCLES) + htLoopMaxCycles rem ∧
        c.blocks ≤ htLayerMaxBlocks l - 1 + htLoopMaxBlocks rem ∧
        (match out with
         | none => t.pc = VR_PC_ver_fail
         | some rawTop => t.pc = 0x1158#64 ∧ HoutRawAt t rawTop ∧ PkAt t pk))
      ?_).conseq (by
        have hls : htLoopMaxSteps (rem + 1) = htLayerMaxSteps l + htLoopMaxSteps rem := rfl
        have hstGe : 49 ≤ htLayerMaxSteps l := by unfold htLayerMaxSteps; omega
        omega) (by
        rintro t out _ ⟨u4, hwAns, c1, c2, ⟨c', ⟨rfl, rfl⟩, -, rfl⟩, -, ⟨hs2, hc2, hb2, hout⟩, -, rfl⟩ _
        have hblk1 : (wireHWots l tree leaf (p.ctrsHt ⟨l, hlD⟩) cur.1 cur.2).blocks = 1 := wireHWots_blocks ..
        have hls : htLoopMaxSteps (rem + 1) = htLayerMaxSteps l + htLoopMaxSteps rem := rfl
        have hlc : htLoopMaxCycles (rem + 1) = htLayerMaxCycles l + htLoopMaxCycles rem := rfl
        have hlb : htLoopMaxBlocks (rem + 1) = htLayerMaxBlocks l + htLoopMaxBlocks rem := rfl
        have hstGe : 49 ≤ htLayerMaxSteps l := by unfold htLayerMaxSteps; omega
        have hcyGe : 48 + ORACLE_QUERY_RISCV_CYCLES ≤ htLayerMaxCycles l := by
          unfold htLayerMaxCycles ORACLE_QUERY_RISCV_CYCLES; dsimp only; split_ifs <;> omega
        have hblGe : 1 ≤ htLayerMaxBlocks l := by
          unfold htLayerMaxBlocks; dsimp only; split_ifs <;> omega
        refine ⟨by simp only [ExecCost.add, hls]; omega,
          by simp only [ExecCost.add, hlc, hblk1, Nat.mul_one]; omega,
          by simp only [ExecCost.add, hlb, hblk1]; omega, hout⟩)
    intro u4 hwAns c1 ⟨c', ⟨hu4Eq, hc'Eq⟩, _, _⟩ _
    subst hu4Eq
    have hu4pc : (writeHash u3 hwAns).pc = 0x1138#64 := by change u3.pc + 4#64 = 0x1138#64; rw [hu3pc]; rfl
    have hmem34 : MemEqOutside [(0x1200, 0x1220)] u3 (writeHash u3 hwAns) :=
      writeHash_memEqOutside u3 hwAns ADDR_HOUT hu3_12 (by decide)
    have hhout4 : HoutAt (writeHash u3 hwAns) hwAns := by
      have hw := writeHash_getMem_eq u3 hwAns
      rw [hu3_12] at hw
      exact hw
    have hro4 : RoDataAt (writeHash u3 hwAns) :=
      RoDataAt.of_memEqOutside (RoDataAt.of_memEqOutside hro hmem03 (by intro r hr; simp at hr; subst hr; simp [RODATA_LO]))
        hmem34 (by intro r hr; simp at hr; subst hr; simp [RODATA_LO])
    -- 3. `mv a0, gp` (`idx 78`) + `jal decode_wots` (`idx 79`) + `decodeWots_spec`
    have hstMv := symRun_sound vrSymMvA0 (vr_code_at 78 1 (by decide) _ _ rfl rfl) (writeHash u3 hwAns) hu4pc trivial
    set u5 := vrSymMvA0.res.st.toState (writeHash u3 hwAns) (vrSymMvA0.res.pc.eval (writeHash u3 hwAns)) with hu5
    have hu5pc : u5.pc = 0x113c#64 := by simp only [hu5, SymState.toState_pc, vrSymMvA0.res, E.eval]
    have hmem45 : ∀ a, u5.getMem a = (writeHash u3 hwAns).getMem a := SymState.memEq_of_nil vrMemNil_MvA0 _ _
    have hu5_10 : u5.getReg .x10 = BitVec.ofNat 64 l := by
      simp only [hu5, SymState.toState_getReg, vrSymMvA0.res, RegFile.get, E.eval, writeHash_getReg, hu3_3]
    have hstJalDW := vr_jal_at 79 0x654000ef#32 0x654#21 rfl rfl u5 (by simpa using hu5pc)
    set u6 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 0x654#21) with hu6
    have hu6pc : u6.pc = VR_PC_decode_wots := by rw [hu6]; change u5.pc + signExtend21 0x654#21 = VR_PC_decode_wots; rw [hu5pc]; decide
    have hu6_1 : u6.getReg .x1 = 0x1140#64 := by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu5pc]; rfl
    have hu6_10 : u6.getReg .x10 = BitVec.ofNat 64 l := by
      rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu5_10]
    have hmem46 : ∀ a, u6.getMem a = (writeHash u3 hwAns).getMem a := fun a => by
      rw [hu6, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem45]
    have hro6 : RoDataAt u6 := fun i hi => by simp [MachineState.getByte, hmem46]; exact hro4 i hi
    have hhout6 : HoutAt u6 hwAns := ⟨(hmem46 _).trans hhout4.1, (hmem46 _).trans hhout4.2.1,
      (hmem46 _).trans hhout4.2.2.1, (hmem46 _).trans hhout4.2.2.2⟩
    obtain ⟨u7, stDW, cycDW, hstDWLe, hcycDWLe, hstDW, hu7pc, hu7_10, hu7Dig, hregDW, hmemDW⟩ :=
      decodeWots_spec codeAt_decodeWots_verify u6 hu6pc hro6 l hlD hwAns hu6_10 hhout6
    have hcycDWLe580 : cycDW ≤ 580 := by
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hlD; omega
      rcases this with h | h | h | h <;> (rw [h] at hcycDWLe; simp only [htL] at hcycDWLe; omega)
    have hu7pc' : u7.pc = 0x1140#64 := by rw [hu7pc, hu6_1]; decide
    -- 4. `beqz a0, ver_fail` (`idx 80`)
    have hstBr80 := symRun_sound vrSymBr80 (vr_code_at 80 1 (by decide) _ _ rfl rfl) u7 hu7pc' trivial
    set u8 := vrSymBr80.res.st.toState u7 (vrSymBr80.res.pc.eval u7) with hu8
    have hmem78 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil vrMemNil_Br80 u7 _
    have hstToU8 : Steps verifyImage (writeHash u3 hwAns) (stDW + 3) (cycDW + 3) u8 := by
      have hmv : vrSymMvA0.res.steps = 1 ∧ vrSymMvA0.res.cycles = 1 := ⟨rfl, rfl⟩
      have hbr : vrSymBr80.res.steps = 1 ∧ vrSymBr80.res.cycles = 1 := ⟨rfl, rfl⟩
      exact Steps.of_eq (((hstMv.trans hstJalDW).trans hstDW).trans hstBr80) (by omega) (by omega)
    rw [show D_LAYERS - (rem + 1) = l from rfl]
    cases hdec : decodeHWots l hwAns with
    | none =>
      have hu8pc : u8.pc = VR_PC_ver_fail := by
        simp only [hu8, SymState.toState_pc, vrSymBr80.res, E.eval, CmpOp.eval, hu7_10, hdec, Option.isSome_none]
        decide
      exact (SimRun.of_steps_val none hstToU8).conseq
        (m' := htLayerMaxSteps l - 49 + htLoopMaxSteps rem)
        (by unfold htLayerMaxSteps; omega)
        (by
          rintro t out c ⟨rfl, rfl, rfl⟩ _
          dsimp only
          exact ⟨by unfold htLayerMaxSteps; omega,
            by unfold htLayerMaxCycles ORACLE_QUERY_RISCV_CYCLES; dsimp only; split_ifs <;> omega,
            by unfold htLayerMaxBlocks; dsimp only; split_ifs <;> omega, hu8pc⟩)
    | some d =>
      have hu8pc : u8.pc = 0x1144#64 := by
        simp only [hu8, SymState.toState_pc, vrSymBr80.res, E.eval, CmpOp.eval, hu7_10, hdec, Option.isSome_some]
        decide
      have hvalidD : ValidWots l d := by
        unfold decodeHWots at hdec
        dsimp only at hdec
        split_ifs at hdec with h1 h2 <;> cases hdec
        exact h2
      -- 5. `jal ht_ver_tree` (`idx 81`) + `VerTree.htVerTree_spec`
      have hstJalHVT := vr_jal_at 81 0x391000ef#32 0xb90#21 rfl rfl u8 (by simpa using hu8pc)
      set u9 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 0xb90#21) with hu9
      have hu9pc : u9.pc = VR_PC_ht_ver_tree := by rw [hu9]; change u8.pc + signExtend21 0xb90#21 = VR_PC_ht_ver_tree; rw [hu8pc]; decide
      have hu9_1 : u9.getReg .x1 = 0x1148#64 := by rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu8pc]; rfl
      have hreg8 : ∀ r : Reg, u8.getReg r = u7.getReg r := fun r =>
        SymState.regsPreserved vrPres_Br80 u7 _ r (by simp)
      have hreg_u5 : ∀ r : Reg, r ≠ .x10 → u5.getReg r = u3.getReg r := fun r hr =>
        (SymState.regsPreserved vrPres_MvA0 (writeHash u3 hwAns) _ r (by simp [hr])).trans (writeHash_getReg u3 hwAns r)
      have hu9_pres : ∀ r : Reg, r ∉ (.x1 :: .x10 :: decodeWotsClob) → u9.getReg r = u3.getReg r := fun r hr => by
        have h1 : r ≠ .x1 := fun h => hr (by simp [h])
        have h10 : r ≠ .x10 := fun h => hr (by simp [h])
        have hdw : r ∉ decodeWotsClob := fun h => hr (by simp [h])
        rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hreg8,
          hregDW r hdw, hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hreg_u5 r h10]
      have hu9_2  : u9.getReg .x2  = BitVec.ofNat 64 RODATA_LO := (hu9_pres .x2  (by decide)).trans hsp3
      have hu9_3  : u9.getReg .x3  = BitVec.ofNat 64 l         := (hu9_pres .x3  (by decide)).trans hu3_3
      have hu9_9  : u9.getReg .x9  = BitVec.ofNat 64 tree      := (hu9_pres .x9  (by decide)).trans hu3_9
      have hu9_18 : u9.getReg .x18 = BitVec.ofNat 64 leaf      := (hu9_pres .x18 (by decide)).trans hu3_18
      have hmem79 : ∀ a, u9.getMem a = u7.getMem a := fun a => by
        rw [hu9, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem78]
      have hro9 : RoDataAt u9 :=
        RoDataAt.of_memEqOutside hro6 (fun a ha => (hmem79 a).trans (hmemDW a ha))
          (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [RODATA_LO])
      have hdigCtrs := hu7Dig d hdec
      have hdig9 : HtDigitsAt u9 l d := fun ci => by
        simp only [MachineState.getByte, hmem79]; exact hdigCtrs.1 ci
      have hctr9 : HtCtrsAt u9 l d := by rw [HtCtrsAt, hmem79]; exact hdigCtrs.2
      have hmem_s_9 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1320), (0x1360, 0x1368)] s u9 := by
        intro a ha
        have h1 : ∀ r ∈ ([(0x1300, 0x1320), (0x1360, 0x1368)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
          fun r hr => ha r (by
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            · rcases List.mem_singleton.mp hr' with rfl
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        have h2 : ∀ r ∈ ([(0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
          fun r hr => ha r (by
            rcases List.mem_singleton.mp hr with rfl
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have h3 : ∀ r ∈ ([(0x1000, 0x1040)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
          fun r hr => ha r (by
            rcases List.mem_singleton.mp hr with rfl
            exact List.mem_cons_self ..)
        rw [hmem79, hmemDW a h1, hmem46, hmem34 a h2, hmem03 a h3]
      have hna9 : HtNarrAt u9 p := by
        have hpresN : ∀ idx < 180, ∀ nd, NarrAt s idx nd → NarrAt u9 idx nd := by
          intro idx hidx nd hnd
          have hd : ∀ off ≤ 16, u9.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off) := fun off hoff =>
            hmem_s_9 _ (by
              intro r hr; right
              have hna' : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
                rw [BitVec.toNat_add, narrAddr_toNat idx hidx, BitVec.toNat_ofNat]; omega
              rw [hna']; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl <;> omega)
          exact ⟨by simpa [BitVec.add_zero] using (hd 0 (by decide)).trans (by simpa [BitVec.add_zero] using hnd.1),
            (hd 8 (by decide)).trans hnd.2.1, (hd 16 (by decide)).trans hnd.2.2⟩
        exact ⟨fun k => hpresN k.val (by have := k.isLt; unfold STEP1_SLOTS at this; omega) _ (hna.1 k),
          fun k => hpresN (STEP1_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS at *; omega) _ (hna.2.1 k),
          fun k => hpresN (STEP1_SLOTS + CHAIN_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; omega) _ (hna.2.2 k)⟩
      have hspCond : 0x10000 + 64 ≤ (BitVec.ofNat 64 RODATA_LO).toNat ∧
          (BitVec.ofNat 64 RODATA_LO).toNat ≤ RODATA_LO ∧
          (BitVec.ofNat 64 RODATA_LO).toNat % 8 = 0 := by
        simp [RODATA_LO]
      have hHvt := htVerTree_spec ⟨l, hl⟩ tree leaf d p (BitVec.ofNat 64 RODATA_LO) hspCond
        hleafLt hvalidD.1 u9 hu9pc hu9_2 hu9_3 hu9_9 hu9_18 hro9 hdig9 hctr9 hna9
      dsimp only at hHvt
      rw [htVerTreeMLocal_eq l tree leaf d p] at hHvt
      have hRunHvt := SimRun.steps_then (hstToU8.trans hstJalHVT) hHvt
      dsimp only
      rw [← bind_assoc]
      -- Bind the result of `ht_ver_tree` (`Sum.inl nextChild` for `l < 3`, `Sum.inr rawTop` for `l = 3`)
      refine (hRunHvt.bind (m₂ := 4 + htLoopMaxSteps rem)
        (P₂ := fun _ _ _ t out c =>
          c.steps ≤ 4 + htLoopMaxSteps rem ∧
          c.cycles ≤ 4 + htLoopMaxCycles rem ∧
          c.blocks ≤ htLoopMaxBlocks rem ∧
          (match out with
           | none => t.pc = VR_PC_ver_fail
           | some rawTop => t.pc = 0x1158#64 ∧ HoutRawAt t rawTop ∧ PkAt t pk))
        ?_).conseq (by unfold htLayerMaxSteps; omega) (by
          rintro t out _ ⟨u10, climb, ca, cb, ⟨c', ⟨_, _, _, _, hsta, hcyca, hblka, _⟩, -, rfl⟩, -, ⟨hstb, hcycb, hblkb, hout⟩, -, rfl⟩ _
          refine ⟨by simp only [ExecCost.add, htLayerMaxSteps]; omega,
            by simp only [ExecCost.add, htLayerMaxCycles, ORACLE_QUERY_RISCV_CYCLES] at hcyca ⊢; split_ifs at hcyca ⊢ <;> omega,
            by simp only [ExecCost.add, htLayerMaxBlocks] at hblka ⊢; split_ifs at hblka ⊢ <;> omega, hout⟩)
      intro u10 climb ca ⟨c', ⟨hu10pc, hres10, hregHVT, hmemHVT, _, _, _, _⟩, _, _⟩ _
      have hu10pc' : u10.pc = 0x1148#64 := by rw [hu10pc, hu9_1]; decide
      -- `vrBlkHtPost` (`[82..86)`, 4 steps, 4 cycles)
      have hstPost := symRun_sound vrSymHtPost (vr_code_at 82 4 (by decide) _ _ rfl rfl) u10 hu10pc' trivial
      set u11 := vrSymHtPost.res.st.toState u10 (vrSymHtPost.res.pc.eval u10) with hu11
      have hregPost : RegsPreserved [.x3, .x4, .x5] u10 u11 := SymState.regsPreserved vrPres_HtPost u10 _
      have hmem10_11 : ∀ a, u11.getMem a = u10.getMem a := SymState.memEq_of_nil vrMemNil_HtPost u10 _
      have hu10_2 : u10.getReg .x2 = BitVec.ofNat 64 RODATA_LO := (hregHVT .x2 (by decide)).trans hu9_2
      have hu10_3 : u10.getReg .x3 = BitVec.ofNat 64 l := (hregHVT .x3 (by decide)).trans hu9_3
      have hu10_9 : u10.getReg .x9 = BitVec.ofNat 64 tree := (hregHVT .x9 (by decide)).trans hu9_9
      have hmem_s_11 : MemEqOutside
          [(0x1000, 0x1180), (0x1200, 0x1220), (0x1300, 0x1320), (0x1360, 0x1368),
           (0x1380, 0x13C0), (0x1400, 0x1600), (RODATA_LO - 64, RODATA_LO)] s u11 := by
        intro a ha
        have ha9 : ∀ r ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1320), (0x1360, 0x1368)] : List (Nat × Nat)),
            a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · have := ha (0x1000, 0x1180) (by simp); omega
          · exact ha (0x1200, 0x1220) (by simp)
          · exact ha (0x1300, 0x1320) (by simp)
          · exact ha (0x1360, 0x1368) (by simp)
        have haH : ∀ r ∈ htMemRanges (BitVec.ofNat 64 RODATA_LO), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp only [htMemRanges, htWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · have := ha (RODATA_LO - 64, RODATA_LO) (by simp); simpa [RODATA_LO] using this
          · exact ha (0x1000, 0x1180) (by simp)
          · exact ha (0x1200, 0x1220) (by simp)
          · exact ha (0x1380, 0x13C0) (by simp)
          · exact ha (0x1400, 0x1600) (by simp)
        rw [hmem10_11, hmemHVT a haH, hmem_s_9 a ha9]
      have hpk11 : PkAt u11 pk := by
        have hdisj : ∀ off ≤ 8, u11.getMem (ADDR_PK + BitVec.ofNat 64 off) = s.getMem (ADDR_PK + BitVec.ofNat 64 off) := fun off hoff =>
          hmem_s_11 _ (by
            intro r hr; left
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.toNat_add, show (ADDR_PK : Word).toNat = 0 from rfl, BitVec.toNat_ofNat, h64,
              Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
              Nat.mod_eq_of_lt (by omega : 0 + off < 18446744073709551616)]
            simp only [RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        exact ⟨by simpa [BitVec.add_zero] using (hdisj 0 (by decide)).trans (by simpa [BitVec.add_zero] using hpk.1),
          (hdisj 8 (by decide)).trans hpk.2⟩
      cases climb with
      | inl nextChild =>
        have hlLt3 : l < 3 := hres10.1
        have hremPos : rem ≥ 1 := by omega
        have hu11pc : u11.pc = VR_PC_ver_ht_loop := by
          simp only [hu11, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hu10_3]
          have hlt : BitVec.ult (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.ult, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl,
              show (4#64 : Word).toNat = 4 from rfl, BitVec.toNat_ofNat, h64,
              Nat.mod_eq_of_lt (by omega : l < 18446744073709551616),
              Nat.mod_eq_of_lt (by omega : l + 1 < 18446744073709551616), decide_eq_true_eq]
            omega
          rw [hlt]; rfl
        have hu11_2 : u11.getReg .x2 = BitVec.ofNat 64 RODATA_LO := (hregPost .x2 (by decide)).trans hu10_2
        have hu11_3 : u11.getReg .x3 = BitVec.ofNat 64 (4 - rem) := by
          simp only [hu11, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hu10_3]
          rw [bv_ofNat_add l 1, show l + 1 = 4 - rem by omega]
        have hu11_4 : u11.getReg .x4 = BitVec.ofNat 64 tree := by
          simp only [hu11, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hu10_9]
        have hro11 : RoDataAt u11 :=
          RoDataAt.of_memEqOutside hro hmem_s_11 (by
            intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RODATA_LO])
        have hctrs11 : CtrsAt u11 p.ctrsHt := fun j => by
          have hj := j.isLt; unfold D_LAYERS at hj
          rw [hmem_s_11 _ (by
            intro r hr
            have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * j.val)).toNat = 0x1340 + 8 * j.val := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_CTRS]; omega
            rw [ha]; simp only [RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
          exact hctrs j
        have hna11 : HtNarrAt u11 p := by
          have hpresN : ∀ idx < 180, ∀ nd, NarrAt s idx nd → NarrAt u11 idx nd := by
            intro idx hidx nd hnd
            have hd : ∀ off ≤ 16, u11.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off) := fun off hoff =>
              hmem_s_11 _ (by
                intro r hr
                have hna' : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
                  rw [BitVec.toNat_add, narrAddr_toNat idx hidx, BitVec.toNat_ofNat]; omega
                rw [hna']; simp only [RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
            exact ⟨by simpa [BitVec.add_zero] using (hd 0 (by decide)).trans (by simpa [BitVec.add_zero] using hnd.1),
              (hd 8 (by decide)).trans hnd.2.1, (hd 16 (by decide)).trans hnd.2.2⟩
          exact ⟨fun k => hpresN k.val (by have := k.isLt; unfold STEP1_SLOTS at this; omega) _ (hna.1 k),
            fun k => hpresN (STEP1_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS at *; omega) _ (hna.2.1 k),
            fun k => hpresN (STEP1_SLOTS + CHAIN_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; omega) _ (hna.2.2 k)⟩
        have hch11 : ChildAt u11 nextChild.1 nextChild.2 := by
          have hc := hres10.2
          exact ⟨⟨(hmem10_11 _).trans hc.1.1, (hmem10_11 _).trans hc.1.2.1, (hmem10_11 _).trans hc.1.2.2⟩,
            ⟨(hmem10_11 _).trans hc.2.1, (hmem10_11 _).trans hc.2.2.1, (hmem10_11 _).trans hc.2.2.2⟩⟩
        have htreeLt : tree < 2 ^ (37 - htBitOffset (4 - rem)) := by
          rw [show 4 - rem = l + 1 by omega, htBitOffset_succ l hlLt3, htreeDef]
          have hbh := htBitOffset_add_height l hl
          have hpow : 2 ^ (37 - htBitOffset l) = 2 ^ (37 - (htBitOffset l + htHeight l)) * 2 ^ hlH := by
            rw [← Nat.pow_add, show 37 - (htBitOffset l + htHeight l) + hlH = 37 - htBitOffset l by omega]
          exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hpos)
        have hRec := ih (by omega) tree nextChild u11 hremPos htreeLt hu11pc hu11_2 hu11_3 hu11_4
          hro11 hpk11 hctrs11 hna11 hch11
        have hpostEq : vrSymHtPost.res.steps = 4 ∧ vrSymHtPost.res.cycles = 4 := ⟨rfl, rfl⟩
        exact (SimRun.steps_then (Steps.of_eq hstPost hpostEq.1 hpostEq.2) hRec).conseq
          (by omega)
          (by
            rintro t out _ ⟨c', ⟨hs, hc, hb, hout⟩, -, rfl⟩ _
            exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
              by simp [ExecCost.add]; omega, hout⟩)
      | inr rawTop =>
        have hlEq3 : l = 3 := hres10.1
        have hrem0 : rem = 0 := by omega
        subst hrem0
        have hu11pc : u11.pc = 0x1158#64 := by
          simp only [hu11, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hu10_3, hlEq3]
          decide
        have hraw11 : HoutRawAt u11 rawTop := by
          have hr := hres10.2
          exact ⟨(hmem10_11 _).trans hr.1, (hmem10_11 _).trans hr.2.1,
            (hmem10_11 _).trans hr.2.2.1, (hmem10_11 _).trans hr.2.2.2⟩
        have hpostEq : vrSymHtPost.res.steps = 4 ∧ vrSymHtPost.res.cycles = 4 := ⟨rfl, rfl⟩
        exact (SimRun.of_steps_val (some rawTop) (Steps.of_eq hstPost hpostEq.1 hpostEq.2)).conseq
          (by unfold htLoopMaxSteps; omega)
          (by
            rintro t out c ⟨rfl, rfl, rfl⟩ _
            dsimp only
            exact ⟨by unfold htLoopMaxSteps; omega, by unfold htLoopMaxCycles; omega,
              by unfold htLoopMaxBlocks; omega, hu11pc, hraw11, hpk11⟩)

/-! ============================================================================
    SECTION 5: Full `VR_CODE_start` Refinement (`vrStart_spec`) & Top-Level Proofs
    ============================================================================ -/

def VR_MAX_STEPS : Nat := 115000
def VR_MAX_CYCLES : Nat := 570200
def VR_MAX_BLOCKS : Nat := 2332

private theorem htLoop_bounds_eval :
    htLoopMaxSteps 4 ≤ 65000 ∧
    htLoopMaxCycles 4 ≤ 300000 ∧
    htLoopMaxBlocks 4 = 1788 := by
  decide

private theorem pkRootOf_eq_iff (rawTop : BitVec 256) (pk : PublicKey) :
    (rawTop.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧
     rawTop.extractLsb' 64 64 = pk.extractLsb' 64 64) ↔ pkRootOf rawTop = pk := by
  constructor
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold pkRootOf
    by_cases h64 : i < 64
    · have := congrArg (fun w : Word => w.getLsbD i) h0
      simpa [BitVec.getLsbD_extractLsb', h64, hi] using this
    · have := congrArg (fun w : Word => w.getLsbD (i - 64)) h1
      have hlt : i - 64 < 64 := by omega
      simpa [BitVec.getLsbD_extractLsb', hlt, hi, show 64 + (i - 64) = i by omega] using this
  · intro h; subst h
    refine ⟨?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [pkRootOf, BitVec.getLsbD_extractLsb', hi, show i < 128 by omega, show 64 + i < 128 by omega])

theorem vrStart_spec (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SimRun verifyImage (initialState submission .verify (msg, pk, sig))
      (verifyIdeal (msg, pk, sig)) VR_MAX_STEPS
      (fun t out c =>
        c.steps ≤ VR_MAX_STEPS ∧
        c.cycles ≤ VR_MAX_CYCLES - 1 ∧
        c.blocks ≤ VR_MAX_BLOCKS ∧
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if out.isSome then 0#64 else 1#64)) := by
  set s0 := initialState submission .verify (msg, pk, sig) with hs0
  obtain ⟨h0pc, h0sp, h0ro, h0msg, h0pk, h0sig⟩ := initialState_verify_props msg pk sig
  -- 1. `jal unpack_sig` (`idx 0`) + `unpackSig_verify_spec` + `bnez a0, ver_fail` (`idx 1`)
  have hstJalUS := vr_jal_at 0 0x3d8000ef#32 0x3d8#21 rfl rfl s0 (by simpa [VR_PC_start] using h0pc)
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x3d8#21) with hs1
  have hs1pc : s1.pc = VR_PC_unpack_sig := by rw [hs1]; change s0.pc + signExtend21 0x3d8#21 = VR_PC_unpack_sig; rw [h0pc]; decide
  have hs1_1 : s1.getReg .x1 = 0x1004#64 := by rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h0pc]; rfl
  have hs1_2 : s1.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h0sp]
  have hmem01 : ∀ a, s1.getMem a = s0.getMem a := fun a => by rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs1ro : RoDataAt s1 := fun i hi => by simp [MachineState.getByte, hmem01]; exact h0ro i hi
  have hs1sig : readBuffer s1 LAYOUT_SIG S_BYTES = sig := by
    rw [← h0sig]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [readBuffer_getLsbD s1 _ _ i hi, readBuffer_getLsbD s0 _ _ i hi]; simp [MachineState.getByte, hmem01]
  obtain ⟨s2, kUS, cycUS, hkUS, hcycUS, _, hstUS, hs2pc, hregUS, hmemUS, hs2ro, houtUS⟩ :=
    unpackSig_verify_spec s1 hs1pc
      (by rw [hs1_2]; simp [RODATA_LO]) (by rw [hs1_2]; simp [RODATA_LO]) (by rw [hs1_2]; simp [RODATA_LO]) hs1ro
  rw [hs1sig] at houtUS
  have hs2pc' : s2.pc = 0x1004#64 := by rw [hs2pc, hs1_1]; decide
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 RODATA_LO := (hregUS .x2 (by decide)).trans hs1_2
  have hstBr1 := symRun_sound vrSymBr1 (vr_code_at 1 1 (by decide) _ _ rfl rfl) s2 hs2pc' trivial
  set s3 := vrSymBr1.res.st.toState s2 (vrSymBr1.res.pc.eval s2) with hs3
  have hmem23 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNil_Br1 s2 _
  have hstToS3 : Steps verifyImage s0 (kUS + 2) (cycUS + 2) s3 := by
    have hbr : vrSymBr1.res.steps = 1 ∧ vrSymBr1.res.cycles = 1 := ⟨rfl, rfl⟩
    exact Steps.of_eq ((hstJalUS.trans hstUS).trans hstBr1) (by omega) (by omega)
  unfold verifyIdeal; dsimp only
  cases hdecSig : decodeSig sig with
  | none =>
    rw [hdecSig] at houtUS
    have hs3pc : s3.pc = VR_PC_ver_fail := by
      simp only [hs3, SymState.toState_pc, vrSymBr1.res, E.eval, CmpOp.eval, houtUS]; decide
    obtain ⟨t, hstF, htpc, hft, ht5, ht10⟩ := vr_fail_steps s3 hs3pc
    exact (SimRun.of_steps_val none (hstToS3.trans hstF)).conseq
      (by unfold VR_MAX_STEPS; omega)
      (by
        rintro u out c ⟨rfl, rfl, rfl⟩ _
        dsimp only
        exact ⟨by unfold VR_MAX_STEPS; omega, by unfold VR_MAX_CYCLES; omega, by unfold VR_MAX_BLOCKS; omega,
          hft, ht5, by simpa using ht10⟩)
  | some p =>
    rw [hdecSig] at houtUS
    obtain ⟨hs2_10, hs2ctrs, hs2narr⟩ := houtUS
    have hEncP : Encodable p := decodeSig_encodable hdecSig
    have hs3pc : s3.pc = 0x1008#64 := by
      simp only [hs3, SymState.toState_pc, vrSymBr1.res, E.eval, CmpOp.eval, hs2_10]; decide
    have hmem03 : MemEqOutside (unpackSigRanges (BitVec.ofNat 64 RODATA_LO)) s0 s3 := fun a ha =>
      (hmem23 a).trans ((hmemUS a (by simpa [hs1_2] using ha)).trans (hmem01 a))
    have hs3msg : MsgAt s3 msg := by
      have hd : ∀ off ≤ 24, s3.getMem (ADDR_MSG + BitVec.ofNat 64 off) = s0.getMem (ADDR_MSG + BitVec.ofNat 64 off) := fun off hoff =>
        hmem03 _ (by
          intro r hr; left
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, show (ADDR_MSG : Word).toNat = 0x30 from rfl, BitVec.toNat_ofNat, h64,
            Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : 0x30 + off < 18446744073709551616)]
          simp only [RODATA_LO, unpackSigRanges, unpackBodyRanges, List.mem_cons, List.not_mem_nil, or_false,
            show (16776560#64 : Word).toNat = 16776560 from rfl] at hr ⊢
          rcases hr with rfl | rfl | rfl | rfl <;> omega)
      exact ⟨by simpa [BitVec.add_zero] using (hd 0 (by decide)).trans (by simpa [BitVec.add_zero] using h0msg.1),
        (hd 8 (by decide)).trans h0msg.2.1, (hd 16 (by decide)).trans h0msg.2.2.1, (hd 24 (by decide)).trans h0msg.2.2.2⟩
    have hs3pk : PkAt s3 pk := by
      have hd : ∀ off ≤ 8, s3.getMem (ADDR_PK + BitVec.ofNat 64 off) = s0.getMem (ADDR_PK + BitVec.ofNat 64 off) := fun off hoff =>
        hmem03 _ (by
          intro r hr; left
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, show (ADDR_PK : Word).toNat = 0 from rfl, BitVec.toNat_ofNat, h64,
            Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : 0 + off < 18446744073709551616)]
          simp only [RODATA_LO, unpackSigRanges, unpackBodyRanges, List.mem_cons, List.not_mem_nil, or_false,
            show (16776560#64 : Word).toNat = 16776560 from rfl] at hr ⊢
          rcases hr with rfl | rfl | rfl | rfl <;> omega)
      exact ⟨by simpa [BitVec.add_zero] using (hd 0 (by decide)).trans (by simpa [BitVec.add_zero] using h0pk.1),
        (hd 8 (by decide)).trans h0pk.2⟩
    -- 2. `li a0, 177` (`idx 2`) + `jal read_narr` (`idx 3`) + `vrBlkHmsg` (`[4..23)`) + `H_msg` `ecall` (`idx 23`)
    have hstLi := symRun_sound vrSymLi177 (vr_code_at 2 1 (by decide) _ _ rfl rfl) s3 hs3pc trivial
    set s4 := vrSymLi177.res.st.toState s3 (vrSymLi177.res.pc.eval s3) with hs4
    have hs4pc : s4.pc = 0x100c#64 := by simp only [hs4, SymState.toState_pc, vrSymLi177.res, E.eval]
    have hmem34 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNil_Li177 s3 _
    have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 177 := by
      simp only [hs4, SymState.toState_getReg, vrSymLi177.res, RegFile.get, E.eval]
    have hstJalRN := vr_jal_at 3 0x2cc000ef#32 0x2cc#21 rfl rfl s4 (by simpa using hs4pc)
    set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x2cc#21) with hs5
    have hs5pc : s5.pc = VR_PC_read_narr := by rw [hs5]; change s4.pc + signExtend21 0x2cc#21 = VR_PC_read_narr; rw [hs4pc]; decide
    have hs5_1 : s5.getReg .x1 = 0x1010#64 := by rw [hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4pc]; rfl
    have hs5_10 : s5.getReg .x10 = BitVec.ofNat 64 177 := by
      rw [hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_10]
    have hmem25 : ∀ a, s5.getMem a = s2.getMem a := fun a => by
      rw [hs5, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem34, hmem23]
    obtain ⟨s6, hstRN, hs6pc, hs6_14, hs6_15, _, hregRN, hmem56⟩ :=
      readNarr_spec codeAt_readNarr_verify s5 hs5pc 177 (by decide) hs5_10
    have hs6pc' : s6.pc = 0x1010#64 := by rw [hs6pc, hs5_1]; decide
    have hmem26 : ∀ a, s6.getMem a = s2.getMem a := fun a => (hmem56 a).trans (hmem25 a)
    have hrNarr : NarrAt s2 177 (p.r.zeroExtend 129) := hs2narr.2.2.2
    have hs6_14' : s6.getReg .x14 = BitVec.ofNat 64 (p.r.toNat % 2 ^ 64) := by
      rw [hs6_14, hmem25, hrNarr.1]; unfold nodeLo0
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        hi, decide_true, Bool.true_and, Nat.zero_add, show i < 129 by omega,
        Nat.testBit_mod_two_pow]
      rfl
    have hs6_15' : s6.getReg .x15 = BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) := by
      rw [hs6_15, hmem25, hrNarr.2.1]; unfold nodeLo1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        hi, decide_true, Bool.true_and, show 64 + i < 129 by omega, Nat.testBit_div_two_pow]
      rw [Nat.add_comm 64 i]; rfl
    have hstHmsg := symRun_sound vrSymHmsg (vr_code_at 4 19 (by decide) _ _ rfl rfl) s6 hs6pc' trivial
    set s7 := vrSymHmsg.res.st.toState s6 (vrSymHmsg.res.pc.eval s6) with hs7
    have hs7pc : s7.pc = 0x105c#64 := by simp only [hs7, SymState.toState_pc, vrSymHmsg.res, E.eval]
    have hmem67 : MemEqOutside [(0x1000, 0x1040)] s6 s7 := SymState.memEqOutside (ranges := [(0x1000, 0x1040)]) s6 _ (by
      intro kv hkv addr had
      have hdisj := had (0x1000, 0x1040) (by simp)
      simp only [vrSymHmsg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro heq; rw [heq] at hdisj; simp only [Addr.eval, E.eval] at hdisj; exact absurd hdisj (by decide)))
    have hs7_5 : s7.getReg .x5 = 0#64 := by simp only [hs7, SymState.toState_getReg, vrSymHmsg.res, RegFile.get, E.eval]
    have hs7_10 : s7.getReg .x10 = ADDR_HBUF := by simp only [hs7, SymState.toState_getReg, vrSymHmsg.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs7_11 : s7.getReg .x11 = 64#64 := by simp only [hs7, SymState.toState_getReg, vrSymHmsg.res, RegFile.get, E.eval]
    have hs7_12 : s7.getReg .x12 = ADDR_DIG := by simp only [hs7, SymState.toState_getReg, vrSymHmsg.res, RegFile.get, E.eval, ADDR_DIG]
    have hhvM : hashArgumentsValid s7 = true :=
      hashArgumentsValid_of s7 ADDR_HBUF ADDR_DIG 1 hs7_10 hs7_11 hs7_12 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hqM : hashInput s7 = wireHMsg p.r msg := by
      rw [hashInput_eq_mkQuery s7 ADDR_HBUF 1 (by decide) hs7_10 hs7_11 (by decide) (by decide)]
      unfold wireHMsg; apply mkQuery_congr; intro k hk
      have hmsg6 : MsgAt s6 msg := ⟨(hmem26 _).trans ((hmem23 _).symm.trans hs3msg.1),
        (hmem26 _).trans ((hmem23 _).symm.trans hs3msg.2.1),
        (hmem26 _).trans ((hmem23 _).symm.trans hs3msg.2.2.1),
        (hmem26 _).trans ((hmem23 _).symm.trans hs3msg.2.2.2)⟩
      have hget7 : ∀ a : Word, s7.getMem a = memEval s6 vrSymHmsg.res.st.mem a := fun a => by
        rw [hs7, SymState.toState_getMem]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval, TAG_H_MSG]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        exact hs6_14'
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        exact hs6_15'
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [show (0x30#64 : Word) = ADDR_MSG from rfl]; exact hmsg6.1
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [show (0x38#64 : Word) = ADDR_MSG + 8#64 from rfl]; exact hmsg6.2.1
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [show (0x40#64 : Word) = ADDR_MSG + 16#64 from rfl]; exact hmsg6.2.2.1
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [show (0x48#64 : Word) = ADDR_MSG + 24#64 from rfl]; exact hmsg6.2.2.2
      · rw [hget7]; simp only [ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from rfl,
          vrSymHmsg.res, memEval, Addr.eval, E.eval]
        repeat' first | rw [if_pos trivial] | rw [if_pos rfl] | rw [if_neg (by decide)]
        rfl
    have hs7_2 : s7.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
      have h7 : s7.getReg .x2 = s6.getReg .x2 := by simp only [hs7, SymState.toState_getReg, vrSymHmsg.res, RegFile.get, E.eval]
      have h4 : s4.getReg .x2 = s3.getReg .x2 := by simp only [hs4, SymState.toState_getReg, vrSymLi177.res, RegFile.get, E.eval]
      have h3 : s3.getReg .x2 = s2.getReg .x2 := by simp only [hs3, SymState.toState_getReg, vrSymBr1.res, RegFile.get, E.eval]
      rw [h7, hregRN .x2 (by decide), hs5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h4, h3, hs2_2]
    have hstToS7 : Steps verifyImage s0 (kUS + 30) (cycUS + 30) s7 := by
      have hli : vrSymLi177.res.steps = 1 ∧ vrSymLi177.res.cycles = 1 := ⟨rfl, rfl⟩
      have hhm : vrSymHmsg.res.steps = 19 ∧ vrSymHmsg.res.cycles = 19 := ⟨rfl, rfl⟩
      exact Steps.of_eq ((((hstToS3.trans hstLi).trans hstJalRN).trans hstRN).trans hstHmsg) (by omega) (by omega)
    have hHashM := SimRun.steps_then hstToS7 (SimRun.of_hash (vr_fetch_ecall 23 rfl s7 (by simpa using hs7pc)) hs7_5 hhvM hqM)
    -- Bind over `dig`
    refine (hHashM.bind (m₂ := 87000)
      (P₂ := fun _ _ _ t out c =>
        c.steps ≤ 87000 ∧
        c.cycles ≤ 531000 ∧
        c.blocks ≤ 2331 ∧
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = (if out.isSome then 0#64 else 1#64))
      ?_).conseq (by unfold VR_MAX_STEPS; omega) (by
        rintro t out _ ⟨s8, dig, c1, c2, ⟨c', ⟨rfl, rfl⟩, -, rfl⟩, -, ⟨hs2, hc2, hb2, hft, ht5, ht10⟩, -, rfl⟩ _
        have hblkM : (wireHMsg p.r msg).blocks = 1 := wireHMsg_blocks ..
        refine ⟨by simp [ExecCost.add, VR_MAX_STEPS]; omega,
          by simp [ExecCost.add, VR_MAX_CYCLES, hblkM, ORACLE_QUERY_RISCV_CYCLES]; omega,
          by simp [ExecCost.add, VR_MAX_BLOCKS, hblkM]; omega, hft, ht5, ht10⟩)
    intro s8 dig c1 ⟨c', ⟨hs8Eq, _⟩, _, _⟩ _
    subst hs8Eq
    have hs8pc : (writeHash s7 dig).pc = 0x1060#64 := by change s7.pc + 4#64 = 0x1060#64; rw [hs7pc]; rfl
    have hmem78 : MemEqOutside [(0x1240, 0x1260)] s7 (writeHash s7 dig) :=
      writeHash_memEqOutside s7 dig ADDR_DIG hs7_12 (by decide)
    have hdig8 : DigAt (writeHash s7 dig) dig := by
      have hw := writeHash_getMem_eq s7 dig
      rw [hs7_12] at hw
      exact hw
    have hmem28 : MemEqOutside [(0x1000, 0x1040), (0x1240, 0x1260)] s2 (writeHash s7 dig) := fun a ha =>
      (hmem78 a (fun r hr => ha r (by simp at hr ⊢; tauto))).trans
        ((hmem67 a (fun r hr => ha r (by simp at hr ⊢; tauto))).trans (hmem26 a))
    -- 3. `jal check_hmsg` (`idx 24`) + `checkHMsg_spec` + `beqz a0, ver_fail` (`idx 25`)
    have hstJalCHM := vr_jal_at 24 0x648000ef#32 0x648#21 rfl rfl (writeHash s7 dig) (by simpa using hs8pc)
    set s9 := ((writeHash s7 dig).setReg .x1 ((writeHash s7 dig).pc + 4#64)).setPC ((writeHash s7 dig).pc + signExtend21 0x648#21) with hs9
    have hs9pc : s9.pc = VR_PC_check_hmsg := by rw [hs9]; change (writeHash s7 dig).pc + signExtend21 0x648#21 = VR_PC_check_hmsg; rw [hs8pc]; decide
    have hs9_1 : s9.getReg .x1 = 0x1064#64 := by rw [hs9, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs8pc]; rfl
    have hmem89 : ∀ a, s9.getMem a = (writeHash s7 dig).getMem a := fun a => by rw [hs9, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hdig9 : DigAt s9 dig := ⟨(hmem89 _).trans hdig8.1, (hmem89 _).trans hdig8.2.1, (hmem89 _).trans hdig8.2.2.1, (hmem89 _).trans hdig8.2.2.2⟩
    obtain ⟨s10, kCHM, hkCHM, hstCHM, hs10pc, hs10_10, hregCHM, hmem9_10⟩ :=
      checkHMsg_spec codeAt_checkHMsg_verify s9 hs9pc dig hdig9
    have hs10pc' : s10.pc = 0x1064#64 := by rw [hs10pc, hs9_1]; decide
    have hstBr25 := symRun_sound vrSymBr25 (vr_code_at 25 1 (by decide) _ _ rfl rfl) s10 hs10pc' trivial
    set s11 := vrSymBr25.res.st.toState s10 (vrSymBr25.res.pc.eval s10) with hs11
    have hmem8_11 : ∀ a, s11.getMem a = (writeHash s7 dig).getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNil_Br25 s10 _ a).trans ((hmem9_10 a).trans (hmem89 a))
    have hstToS11 : Steps verifyImage (writeHash s7 dig) (kCHM + 2) (kCHM + 2) s11 := by
      have hbr : vrSymBr25.res.steps = 1 ∧ vrSymBr25.res.cycles = 1 := ⟨rfl, rfl⟩
      exact Steps.of_eq ((hstJalCHM.trans hstCHM).trans hstBr25) (by omega) (by omega)
    cases hdecH : decodeHMsg dig with
    | none =>
      have hs11pc : s11.pc = VR_PC_ver_fail := by
        simp only [hs11, SymState.toState_pc, vrSymBr25.res, E.eval, CmpOp.eval, hs10_10, hdecH, Option.isSome_none]; decide
      obtain ⟨t, hstF, htpc, hft, ht5, ht10⟩ := vr_fail_steps s11 hs11pc
      exact (SimRun.of_steps_val none (hstToS11.trans hstF)).conseq
        (by omega)
        (by rintro u out c ⟨rfl, rfl, rfl⟩ _; dsimp only; exact ⟨by omega, by omega, by omega, hft, ht5, by simpa using ht10⟩)
    | some gd =>
      have hs11pc : s11.pc = 0x1068#64 := by
        simp only [hs11, SymState.toState_pc, vrSymBr25.res, E.eval, CmpOp.eval, hs10_10, hdecH, Option.isSome_some]; decide
      have hs11_2 : s11.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
        have h11 : s11.getReg .x2 = s10.getReg .x2 := by simp only [hs11, SymState.toState_getReg, vrSymBr25.res, RegFile.get, E.eval]
        rw [h11, hregCHM .x2 (by decide), hs9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hs7_2]
      -- 4. `jal extract_ranks` (`idx 26`) + `extractRanks_spec`
      have hstJalER := vr_jal_at 26 0x6b4000ef#32 0x6b4#21 rfl rfl s11 (by simpa using hs11pc)
      set s12 := (s11.setReg .x1 (s11.pc + 4#64)).setPC (s11.pc + signExtend21 0x6b4#21) with hs12
      have hs12pc : s12.pc = VR_PC_extract_ranks := by rw [hs12]; change s11.pc + signExtend21 0x6b4#21 = VR_PC_extract_ranks; rw [hs11pc]; decide
      have hs12_1 : s12.getReg .x1 = 0x106c#64 := by rw [hs12, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs11pc]; rfl
      have hmem8_12 : ∀ a, s12.getMem a = (writeHash s7 dig).getMem a := fun a => by
        rw [hs12, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem8_11]
      have hdig12 : DigAt s12 dig := ⟨(hmem8_12 _).trans hdig8.1, (hmem8_12 _).trans hdig8.2.1,
        (hmem8_12 _).trans hdig8.2.2.1, (hmem8_12 _).trans hdig8.2.2.2⟩
      obtain ⟨s13, hstER, hs13pc, hs13rk, hregER, hmemER⟩ :=
        extractRanks_spec codeAt_extractRanks_verify s12 hs12pc dig gd hdig12 hdecH
      have hs13pc' : s13.pc = 0x106c#64 := by rw [hs13pc, hs12_1]; decide
      -- 5. `jal fts_ver_all` (`idx 27`) + `ftsVerAll_spec`
      have hstJalFTS := vr_jal_at 27 0x019000ef#32 0x818#21 rfl rfl s13 (by simpa using hs13pc')
      set s14 := (s13.setReg .x1 (s13.pc + 4#64)).setPC (s13.pc + signExtend21 0x818#21) with hs14
      have hs14pc : s14.pc = VR_PC_fts_ver_all := by rw [hs14]; change s13.pc + signExtend21 0x818#21 = VR_PC_fts_ver_all; rw [hs13pc']; decide
      have hs14_1 : s14.getReg .x1 = 0x1070#64 := by rw [hs14, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs13pc']; rfl
      have hs14_2 : s14.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
        rw [hs14, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregER .x2 (by decide), hs12, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs11_2]
      have hmem13_14 : ∀ a, s14.getMem a = s13.getMem a := fun a => by rw [hs14, MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hmem2_14 : MemEqOutside [(0x1000, 0x1040), (0x1240, 0x1260), (0x1280, 0x1298)] s2 s14 := fun a ha =>
        (hmem13_14 a).trans ((hmemER a (fun r hr => ha r (by simp at hr ⊢; tauto))).trans
          ((hmem8_12 a).trans (hmem28 a (fun r hr => ha r (by simp at hr ⊢; tauto)))))
      have hs14ro : RoDataAt s14 :=
        RoDataAt.of_memEqOutside hs2ro hmem2_14 (by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> simp [RODATA_LO])
      have hs14dig : DigFtsAt s14 gd.pos.val gd.path53.toNat := by
        have hd0 : s14.getMem ADDR_DIG = ansWord dig 0 := by
          rw [hmem13_14, hmemER _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_DIG]), hmem8_12, hdig8.1]
        have hd1 : s14.getMem (ADDR_DIG + 8#64) = ansWord dig 1 := by
          rw [hmem13_14, hmemER _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_DIG]), hmem8_12, hdig8.2.1]
        have hposEq : gd.pos.val = (ansWord dig 0).toNat / 2 ^ 27 := by
          unfold decodeHMsg decodeHMsgWords at hdecH
          dsimp only at hdecH
          split_ifs at hdecH
          simp only [Option.some.injEq] at hdecH; subst hdecH; rfl
        have hpathEq : gd.path53.toNat = (ansWord dig 1).toNat % 2 ^ 53 := by
          unfold decodeHMsg decodeHMsgWords at hdecH
          dsimp only at hdecH
          split_ifs at hdecH
          simp only [Option.some.injEq] at hdecH; subst hdecH
          dsimp only
          apply Nat.eq_of_testBit_eq; intro i
          change (BitVec.extractLsb' 0 PATH_BITS (ansWord dig 1)).getLsbD i = ((ansWord dig 1).toNat % 2 ^ 53).testBit i
          rw [BitVec.getLsbD_extractLsb', Nat.testBit_mod_two_pow]
          simp only [PATH_BITS, Nat.zero_add]
          rfl
        rw [hposEq, hpathEq]
        exact DigFtsAt.of_words s14 (ansWord dig 0) (ansWord dig 1) hd0 hd1
      have hs14rk : FtsRanksAt s14 gd.midRanks gd.termRank := by
        exact ⟨fun r => by simp [MachineState.getByte, hmem13_14]; exact hs13rk.1 r,
          by simp [MachineState.getByte, hmem13_14]; exact hs13rk.2⟩
      have hs14na : FtsNarrAt s14 p := by
        have hpresN : ∀ idx < 180, ∀ nd, NarrAt s2 idx nd → NarrAt s14 idx nd := by
          intro idx hidx nd hnd
          have hd : ∀ off ≤ 16, s14.getMem (narrAddr idx + BitVec.ofNat 64 off) = s2.getMem (narrAddr idx + BitVec.ofNat 64 off) := fun off hoff =>
            hmem2_14 _ (by
              intro r hr; right
              have hna' : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
                rw [BitVec.toNat_add, narrAddr_toNat idx hidx, BitVec.toNat_ofNat]; omega
              rw [hna']; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> omega)
          exact ⟨by simpa [BitVec.add_zero] using (hd 0 (by decide)).trans (by simpa [BitVec.add_zero] using hnd.1),
            (hd 8 (by decide)).trans hnd.2.1, (hd 16 (by decide)).trans hnd.2.2⟩
        exact ⟨hpresN 4 (by decide) _ (hs2narr.1 ⟨4, by decide⟩),
          fun i => hpresN (5 + i.val) (by omega) _ (hs2narr.2.1 ⟨i.val, by unfold CHAIN_SLOTS; omega⟩),
          fun i => hpresN (137 + i.val) (by omega) _ (hs2narr.2.2.1 ⟨i.val, by unfold MERKLE_SLOTS; omega⟩)⟩
      have hspCond : 0x10000 + 64 ≤ (BitVec.ofNat 64 RODATA_LO).toNat ∧
          (BitVec.ofNat 64 RODATA_LO).toNat ≤ RODATA_LO ∧
          (BitVec.ofNat 64 RODATA_LO).toNat % 8 = 0 := by simp [RODATA_LO]
      have hFts := ftsVerAll_spec gd.pos.val gd.path53.toNat gd.midRanks gd.termRank p
        (BitVec.ofNat 64 RODATA_LO) hspCond s14 hs14pc hs14_2 hs14ro hs14dig hs14rk hs14na
      rw [ftsVerifyLocal_eq_ftsVerifyM gd p] at hFts
      have hRunFts := SimRun.steps_then (((hstToS11.trans hstJalER).trans hstER).trans hstJalFTS) hFts
      -- Bind FTS result -> `li gp, 0` (`idx 28`) -> `vrHtLoop_spec` -> PK compare!
      refine (hRunFts.bind (m₂ := 65020)
        (P₂ := fun _ _ _ t out c =>
          c.steps ≤ 65020 ∧
          c.cycles ≤ 300100 ∧
          c.blocks ≤ 1788 ∧
          fetch verifyImage t = some (.base .ECALL) ∧
          t.getReg .x5 = 1#64 ∧
          t.getReg .x10 = (if out.isSome then 0#64 else 1#64))
        ?_).conseq (by omega) (by
          rintro t out _ ⟨s15, child, c1, c2, ⟨c', ⟨_, _, _, _, _, hst1, hcyc1, hblk1, _⟩, -, rfl⟩, -,
            ⟨hs2, hc2, hb2, hft, ht5, ht10⟩, -, rfl⟩ _
          exact ⟨by simp [ExecCost.add]; omega,
            by simp [ExecCost.add]; omega,
            by simp [ExecCost.add, hblk1, FTS_VERIFY_BLOCKS]; omega, hft, ht5, ht10⟩)
      intro s15 child c1 ⟨c', ⟨hs15pc, hs15_4, hs15ch, hregFTS, hmemFTS, _, _, _, _⟩, _, _⟩ _
      have hs15pc' : s15.pc = 0x1070#64 := by rw [hs15pc, hs14_1]; decide
      -- `li gp, 0` (`idx 28`)
      have hstGp0 := symRun_sound vrSymLiGp0 (vr_code_at 28 1 (by decide) _ _ rfl rfl) s15 hs15pc' trivial
      set s16 := vrSymLiGp0.res.st.toState s15 (vrSymLiGp0.res.pc.eval s15) with hs16
      have hs16pc : s16.pc = VR_PC_ver_ht_loop := by simp only [hs16, SymState.toState_pc, vrSymLiGp0.res, E.eval]; rfl
      have hmem15_16 : ∀ a, s16.getMem a = s15.getMem a := SymState.memEq_of_nil vrMemNil_LiGp0 s15 _
      have hs16_2 : s16.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
        have : s16.getReg .x2 = s15.getReg .x2 := by simp only [hs16, SymState.toState_getReg, vrSymLiGp0.res, RegFile.get, E.eval]
        rw [this, hregFTS .x2 (by decide), hs14_2]
      have hs16_3 : s16.getReg .x3 = BitVec.ofNat 64 0 := by
        simp only [hs16, SymState.toState_getReg, vrSymLiGp0.res, RegFile.get, E.eval]
      have hs16_4 : s16.getReg .x4 = BitVec.ofNat 64 gd.pos.val := by
        have : s16.getReg .x4 = s15.getReg .x4 := by simp only [hs16, SymState.toState_getReg, vrSymLiGp0.res, RegFile.get, E.eval]
        rw [this, hs15_4]
      have hmem2_16 : MemEqOutside
          [(0x1000, 0x1040), (0x1200, 0x1220), (0x1240, 0x1260), (0x1280, 0x1298),
           (0x1380, 0x13C0), (RODATA_LO - 64, RODATA_LO)] s2 s16 := by
        intro a ha
        have haF : ∀ r ∈ ftsMemRanges (BitVec.ofNat 64 RODATA_LO), a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
          intro r hr; simp only [ftsMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ha (0x1000, 0x1040) (by simp)
          · exact ha (0x1200, 0x1220) (by simp)
          · exact ha (0x1380, 0x13C0) (by simp)
          · have := ha (RODATA_LO - 64, RODATA_LO) (by simp); simpa [RODATA_LO] using this
        have ha14 : ∀ r ∈ ([(0x1000, 0x1040), (0x1240, 0x1260), (0x1280, 0x1298)] : List (Nat × Nat)),
            a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => ha r (by simp at hr ⊢; tauto)
        rw [hmem15_16, hmemFTS a haF, hmem2_14 a ha14]
      have hs16ro : RoDataAt s16 :=
        RoDataAt.of_memEqOutside hs2ro hmem2_16 (by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RODATA_LO])
      have hs16pk : PkAt s16 pk := by
        have hd : ∀ off ≤ 8, s16.getMem (ADDR_PK + BitVec.ofNat 64 off) = s2.getMem (ADDR_PK + BitVec.ofNat 64 off) := fun off hoff =>
          hmem2_16 _ (by
            intro r hr; left
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.toNat_add, show (ADDR_PK : Word).toNat = 0 from rfl, BitVec.toNat_ofNat, h64,
              Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
              Nat.mod_eq_of_lt (by omega : 0 + off < 18446744073709551616)]
            simp only [RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
        exact ⟨by simpa [BitVec.add_zero] using (hd 0 (by decide)).trans (by simpa [BitVec.add_zero] using (hmem23 _).symm.trans hs3pk.1),
          (hd 8 (by decide)).trans ((hmem23 _).symm.trans hs3pk.2)⟩
      have hs16ctrs : CtrsAt s16 p.ctrsHt := fun j => by
        have hj := j.isLt; unfold D_LAYERS at hj
        rw [hmem2_16 _ (by
          intro r hr
          have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * j.val)).toNat = 0x1340 + 8 * j.val := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_CTRS]; omega
          rw [ha]; simp only [RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
        exact hs2ctrs j
      have hs16na : HtNarrAt s16 p := by
        have hpresN : ∀ idx < 180, ∀ nd, NarrAt s2 idx nd → NarrAt s16 idx nd := by
          intro idx hidx nd hnd
          have hd : ∀ off ≤ 16, s16.getMem (narrAddr idx + BitVec.ofNat 64 off) = s2.getMem (narrAddr idx + BitVec.ofNat 64 off) := fun off hoff =>
            hmem2_16 _ (by
              intro r hr
              have hna' : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
                rw [BitVec.toNat_add, narrAddr_toNat idx hidx, BitVec.toNat_ofNat]; omega
              rw [hna']; simp only [RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          exact ⟨by simpa [BitVec.add_zero] using (hd 0 (by decide)).trans (by simpa [BitVec.add_zero] using hnd.1),
            (hd 8 (by decide)).trans hnd.2.1, (hd 16 (by decide)).trans hnd.2.2⟩
        exact ⟨fun k => hpresN k.val (by have := k.isLt; unfold STEP1_SLOTS at this; omega) _ (hs2narr.1 k),
          fun k => hpresN (STEP1_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS at *; omega) _ (hs2narr.2.1 k),
          fun k => hpresN (STEP1_SLOTS + CHAIN_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; omega) _ (hs2narr.2.2.1 k)⟩
      have hs16ch : ChildAt s16 child.1 child.2 :=
        ⟨⟨(hmem15_16 _).trans hs15ch.1.1, (hmem15_16 _).trans hs15ch.1.2.1, (hmem15_16 _).trans hs15ch.1.2.2⟩,
         ⟨(hmem15_16 _).trans hs15ch.2.1, (hmem15_16 _).trans hs15ch.2.2.1, (hmem15_16 _).trans hs15ch.2.2.2⟩⟩
      have hHtLoop := vrHtLoop_spec p hEncP pk 4 (by decide) gd.pos.val child s16 (by decide)
        (lt_trans gd.pos.isLt (by decide : HT_INST < 2 ^ (37 - htBitOffset (4 - 4)))) hs16pc hs16_2 hs16_3 hs16_4 hs16ro hs16pk hs16ctrs hs16na hs16ch
      have hgpEq : vrSymLiGp0.res.steps = 1 ∧ vrSymLiGp0.res.cycles = 1 := ⟨rfl, rfl⟩
      have hRunHT := SimRun.steps_then (Steps.of_eq hstGp0 hgpEq.1 hgpEq.2) hHtLoop
      have hLb := htLoop_bounds_eval
      -- 6. Final PK comparison (`[86..99)`) -> `HALT(0)` or `HALT(1)`
      refine (hRunHT.bind (m₂ := 15)
        (P₂ := fun _ _ _ t out c =>
          c.steps ≤ 15 ∧ c.cycles ≤ 15 ∧ c.blocks = 0 ∧
          fetch verifyImage t = some (.base .ECALL) ∧
          t.getReg .x5 = 1#64 ∧
          t.getReg .x10 = (if out.isSome then 0#64 else 1#64))
        ?_).conseq (by omega) (by
          rintro t out _ ⟨s17, topOpt, ca, cb, ⟨c', ⟨hsa, hca, hba, _⟩, -, rfl⟩, -, ⟨hsb, hcb, hbb, hft, ht5, ht10⟩, -, rfl⟩ _
          exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
            by simp [ExecCost.add, hbb]; omega, hft, ht5, ht10⟩)
      intro s17 topOpt ca ⟨c', ⟨_, _, _, h17⟩, _, _⟩ _
      cases topOpt with
      | none =>
        dsimp only
        obtain ⟨t, hstF, _, hft, ht5, ht10⟩ := vr_fail_steps s17 h17
        exact (SimRun.of_steps_val none hstF).conseq (by omega)
          (by rintro u out c ⟨rfl, rfl, rfl⟩ _; dsimp only; exact ⟨by omega, by omega, rfl, hft, ht5, by simpa using ht10⟩)
      | some rawTop =>
        dsimp only
        obtain ⟨hs17pc, hs17raw, hs17pk⟩ := h17
        have hstPk0 := symRun_sound vrSymPk0 (vr_code_at 86 5 (by decide) _ _ rfl rfl) s17 hs17pc trivial
        set s18 := vrSymPk0.res.st.toState s17 (vrSymPk0.res.pc.eval s17) with hs18
        have hmem17_18 : ∀ a, s18.getMem a = s17.getMem a := SymState.memEq_of_nil vrMemNil_Pk0 s17 _
        have hpk0Eq : vrSymPk0.res.steps = 5 ∧ vrSymPk0.res.cycles = 5 := ⟨rfl, rfl⟩
        by_cases h0eq : rawTop.extractLsb' 0 64 = pk.extractLsb' 0 64
        · have hs18pc : s18.pc = 0x116c#64 := by
            simp only [hs18, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
              show (0x1200#64 : Word) = ADDR_HOUT from rfl, show (0#64 : Word) = ADDR_PK from rfl,
              hs17raw.1, hs17pk.1, h0eq, bne_self_eq_false]; rfl
          have hs18_5 : s18.getReg .x5 = ADDR_HOUT := by
            simp only [hs18, SymState.toState_getReg, vrSymPk0.res, RegFile.get, E.eval, ADDR_HOUT]
          have hstPk1 := symRun_sound vrSymPk1 (vr_code_at 91 3 (by decide) _ _ rfl rfl) s18 hs18pc
            (by simp only [Result.obligs, vrSymPk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs18_5]; decide)
          set s19 := vrSymPk1.res.st.toState s18 (vrSymPk1.res.pc.eval s18) with hs19
          have hpk1Eq : vrSymPk1.res.steps = 3 ∧ vrSymPk1.res.cycles = 3 := ⟨rfl, rfl⟩
          have hs19pc_eval : s19.pc = if s18.getMem (s18.getReg .x5 + 8#64) != s18.getMem 8#64 then 0x1184#64 else 0x1178#64 := by
            rw [hs19, SymState.toState_pc]; simp only [vrSymPk1.res, E.eval, CmpOp.eval, BinOp.eval]; rfl
          by_cases h1eq : rawTop.extractLsb' 64 64 = pk.extractLsb' 64 64
          · have hpkMatch : pkRootOf rawTop = pk := (pkRootOf_eq_iff rawTop pk).mp ⟨h0eq, h1eq⟩
            have hs19pc : s19.pc = 0x1178#64 := by
              rw [hs19pc_eval, hs18_5, hmem17_18, hmem17_18, hs17raw.2.1,
                show (8#64 : Word) = ADDR_PK + 8#64 from rfl, hs17pk.2, h1eq, bne_self_eq_false]; rfl
            have hstOk := symRun_sound vrSymOk (vr_code_at 94 2 (by decide) _ _ rfl rfl) s19 hs19pc trivial
            set t := vrSymOk.res.st.toState s19 (vrSymOk.res.pc.eval s19) with ht
            have htpc : t.pc = 0x1180#64 := by simp only [ht, SymState.toState_pc, vrSymOk.res, E.eval]
            have hokEq : vrSymOk.res.steps = 2 ∧ vrSymOk.res.cycles = 2 := ⟨rfl, rfl⟩
            have hstAll : Steps verifyImage s17 10 10 t :=
              Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) (by omega) (by omega)
            rw [if_pos hpkMatch]
            exact (SimRun.of_steps_val (some ()) hstAll).conseq (by omega)
              (by
                rintro u out c ⟨rfl, rfl, rfl⟩ _; dsimp only
                exact ⟨by omega, by omega, rfl, vr_fetch_ecall 96 rfl t (by simpa using htpc),
                  by simp only [ht, SymState.toState_getReg, vrSymOk.res, RegFile.get, E.eval],
                  by simp only [ht, SymState.toState_getReg, vrSymOk.res, RegFile.get, E.eval, Option.isSome_some, ite_true]⟩)
          · have hpkNe : pkRootOf rawTop ≠ pk := fun h => h1eq ((pkRootOf_eq_iff rawTop pk).mpr h).2
            have hs19pc : s19.pc = VR_PC_ver_fail := by
              rw [hs19pc_eval, hs18_5, hmem17_18, hmem17_18, hs17raw.2.1,
                show (8#64 : Word) = ADDR_PK + 8#64 from rfl, hs17pk.2]
              have hne : (rawTop.extractLsb' 64 64 != pk.extractLsb' 64 64) = true := bne_iff_ne.mpr h1eq
              rw [hne]; rfl
            obtain ⟨t, hstF, _, hft, ht5, ht10⟩ := vr_fail_steps s19 hs19pc
            have hstAll : Steps verifyImage s17 10 10 t :=
              Steps.of_eq ((hstPk0.trans hstPk1).trans hstF) (by omega) (by omega)
            rw [if_neg hpkNe]
            exact (SimRun.of_steps_val none hstAll).conseq (by omega)
              (by rintro u out c ⟨rfl, rfl, rfl⟩ _; dsimp only; exact ⟨by omega, by omega, rfl, hft, ht5, by simpa using ht10⟩)
        · have hpkNe : pkRootOf rawTop ≠ pk := fun h => h0eq ((pkRootOf_eq_iff rawTop pk).mpr h).1
          have hs18pc : s18.pc = VR_PC_ver_fail := by
            simp only [hs18, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
              show (0x1200#64 : Word) = ADDR_HOUT from rfl, show (0#64 : Word) = ADDR_PK from rfl,
              hs17raw.1, hs17pk.1, bne_iff_ne, ne_eq, h0eq, not_false_eq_true, ↓reduceIte]; rfl
          obtain ⟨t, hstF, _, hft, ht5, ht10⟩ := vr_fail_steps s18 hs18pc
          have hstAll : Steps verifyImage s17 7 7 t := Steps.of_eq (hstPk0.trans hstF) (by omega) (by omega)
          rw [if_neg hpkNe]
          exact (SimRun.of_steps_val none hstAll).conseq (by omega)
            (by rintro u out c ⟨rfl, rfl, rfl⟩ _; dsimp only; exact ⟨by omega, by omega, rfl, hft, ht5, by simpa using ht10⟩)

theorem verify_execSim (inp : Message × PublicKey × Bytes S_BYTES) (fuel : Nat)
    (hfuel : VR_MAX_STEPS + 1 ≤ fuel) :
    ExecSim
      (fun e out blks _ =>
        e.exit ≠ .unfinished ∧
        (if e.exit = .success then some () else none) = out ∧
        e.cycles ≤ VR_MAX_CYCLES ∧
        e.compressions ≤ VR_MAX_BLOCKS ∧
        e.compressions = blks)
      (Riscv.execute (submission.image .verify) fuel (initialState submission .verify inp))
      (verifyIdeal inp) := by
  rcases inp with ⟨msg, pk, sig⟩
  have hsim := vrStart_spec msg pk sig
  have hexec := hsim fuel (by omega) pure
    (fun e out blks _ =>
      e.exit ≠ .unfinished ∧
      (if e.exit = .success then some () else none) = out ∧
      e.cycles ≤ VR_MAX_CYCLES ∧
      e.compressions ≤ VR_MAX_BLOCKS ∧
      e.compressions = blks)
    (fun t out c ⟨hstLe, hcycLe, hblkLe, hf, h5, h10⟩ _ => by
      have hrem : ∃ rem, fuel - c.steps = rem + 1 := ⟨fuel - c.steps - 1, by omega⟩
      rcases hrem with ⟨rem, hremEq⟩
      rw [hremEq, execute_halt rem hf h5]
      refine .pure ?_
      simp only [Execution.charge, h10, Nat.add_zero]
      have hcyc_pos : 1 ≤ VR_MAX_CYCLES := by decide
      cases out with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by decide, rfl, by omega, hblkLe, trivial⟩
      | some u =>
        cases u
        simp only [Option.isSome_some, ↓reduceIte]
        exact ⟨by decide, rfl, by omega, hblkLe, trivial⟩)
  change ExecSim _ (Riscv.execute verifyImage fuel (initialState submission .verify (msg, pk, sig)))
    (verifyIdeal (msg, pk, sig))
  rw [← bind_pure (verifyIdeal (msg, pk, sig))]
  exact hexec

private theorem verify_cycles_le_aux (h : Hash) (inp : Input submission.sizes .verify)
    (fuel lim : Nat) (hf1 : VR_MAX_STEPS + 1 ≤ fuel) (hf2 : fuel ≤ lim) :
    (evalWithAnswerFn h (Riscv.execute (submission.image .verify) lim
      (initialState submission .verify inp))).cycles ≤ VR_MAX_CYCLES := by
  have hshort := (verify_execSim inp fuel hf1).eval h
  have heq := execute_fuel_mono h (submission.image .verify) fuel
    (initialState submission .verify inp) hshort.1 lim hf2
  rw [heq]
  exact hshort.2.2.1

theorem verify_cycles_le : Submission.VerificationCycles submission VR_MAX_CYCLES := by
  intro h inp
  rw [(KeygenProof.run_eval_fields h submission .verify inp).2.2]
  exact verify_cycles_le_aux h inp (VR_MAX_STEPS + 1) CYCLE_LIMIT le_rfl
    (by unfold VR_MAX_STEPS CYCLE_LIMIT; omega)

private theorem verify_compressions_le_aux (h : Hash) (inp : Input submission.sizes .verify)
    (fuel lim : Nat) (hf1 : VR_MAX_STEPS + 1 ≤ fuel) (hf2 : fuel ≤ lim) :
    (evalWithAnswerFn h (Riscv.execute (submission.image .verify) lim
      (initialState submission .verify inp))).compressions ≤ VR_MAX_BLOCKS := by
  have hshort := (verify_execSim inp fuel hf1).eval h
  have heq := execute_fuel_mono h (submission.image .verify) fuel
    (initialState submission .verify inp) hshort.1 lim hf2
  rw [heq]
  exact hshort.2.2.2.1

theorem verify_compressions_le : Submission.VerificationCompressionLimit submission := by
  intro h inp
  rw [(KeygenProof.run_eval_fields h submission .verify inp).2.1]
  have hblk := verify_compressions_le_aux h inp (VR_MAX_STEPS + 1) CYCLE_LIMIT le_rfl
    (by unfold VR_MAX_STEPS CYCLE_LIMIT; omega)
  have hlim : VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VR_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * submission.sizes.signature := by
    unfold VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR
      VR_MAX_BLOCKS submission Images.cubicSizes
    dsimp only; omega
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hblk) hlim

theorem verify_cycles_lt (h : Hash) (inp : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify inp)).cycles < CYCLE_LIMIT := by
  have hle := verify_cycles_le h inp
  have : VR_MAX_CYCLES < CYCLE_LIMIT := by unfold VR_MAX_CYCLES CYCLE_LIMIT; omega
  omega

end ShrincsGolfCandidate.Cubic3S.Machine.VerifyProof
