import ShrincsGolfCandidate.Bgs4.CarryMachine.PublicInit
import ShrincsGolfCandidate.Bgs4.CarryMachine.SignCompact
namespace ShrincsGolfCandidate.Bgs4.CarryMachine.PublicWiden
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook
open Machine.Rv Machine.Base Machine.SigCodec Machine.TablesAndCtrs
open CarryMachine.PublicInit CarryMachine.PublicImages CarryMachine.VerifyProof CarryMachine.SignCompact CarryMachine.VerTree
open _root_.ShrincsGolfCandidate.Bgs4.CarryMachine.Images (verifyImage verifyStubs VR_PC_widen)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
theorem widen_spec (msg : Message) (pk : PublicKey) (w : Bytes CarryResidueWire.COMPACT_BYTES) :
    ∃ sW : MachineState,
      Steps verifyImage (initialState submission .verify (msg, pk, w)) 5 5 sW ∧
      sW.pc = 0x2458#64 ∧
      sW.getReg .x2 = SP_INIT ∧
      SelTableAt sW ∧
      SigBytesAt sW (CarryPublicWire.widen w) ∧
      (∀ k < 2, sW.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64) ∧
      (∀ k < 4, sW.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64) := by
  set s₀ := initialState submission .verify (msg, pk, w) with hs₀_def
  have hsubJW : CodeAt verifyImage (TP 0) vrBlkJumpW :=
    CodeAt.sub codeAt_verifyTop 0 1 (by rw [verifyTopCode_len]; decide)
  have hst0 : Steps verifyImage s₀ 1 1 _ :=
    symRun_reloc vrSymJumpW vrIndepJumpW hsubJW s₀ (by rw [PublicInit.initialState_verify_pc]; decide) trivial
  set s0a := vrSymJumpW.res.st.toState s₀ (vrSymJumpW.res.pc.eval s₀ + (TP 0 - 0x1000#64)) with hs0a_def
  have hpc0a : s0a.pc = VR_PC_widen := by
    simp only [hs0a_def, SymState.toState_pc, vrSymJumpW.res, E.eval, VR_PC_widen]; decide
  have hregs0a : RegsPreserved [] s₀ s0a := SymState.regsPreserved vrPresJumpW s₀ _
  have hm0a : ∀ a, s0a.getMem a = s₀.getMem a := SymState.memEq_of_nil vrMemNilJumpW s₀ _
  have hsubW : CodeAt verifyImage VR_PC_widen vrBlkWiden :=
    CodeAt.sub CarryMachine.CodeAt.codeAt_VR_stubs 13 4 (by decide)
  have hstW : Steps verifyImage s0a 4 4 _ := symRun_reloc vrSymWiden vrIndepWiden hsubW s0a hpc0a trivial
  set sW := vrSymWiden.res.st.toState s0a (vrSymWiden.res.pc.eval s0a + (VR_PC_widen - 0x1000#64)) with hsW_def
  have hpcW : sW.pc = 0x2458#64 := by
    simp only [hsW_def, SymState.toState_pc, vrSymWiden.res, E.eval, VR_PC_widen]; decide
  have hregsW : RegsPreserved [.x5, .x6] s0a sW := SymState.regsPreserved vrPresWiden s0a _
  have hspW : sW.getReg .x2 = SP_INIT := by
    rw [hregsW .x2 (by decide), hregs0a .x2 (by simp), PublicInit.initialState_verify_sp]
  have htrunc : ((extractByte (s₀.getMem 224#64) 3).zeroExtend 64).truncate 8 =
      extractByte (s₀.getMem 224#64) 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hmemW : ∀ a : Word, sW.getMem a =
      if a = 224#64 then replaceByte (s₀.getMem 224#64) 3 0#8
      else if a = 2968#64 then replaceByte (s₀.getMem 2968#64) 1 (extractByte (s₀.getMem 224#64) 3)
      else s₀.getMem a := by
    intro a
    simp only [hsW_def, SymState.toState_getMem, vrSymWiden.res, memEval, Addr.eval, E.eval, UnOp.eval, BinOp.eval,
      hm0a]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; exact congrArg (replaceByte (s₀.getMem 2968#64) 1) htrunc
    · rfl
  let sMid : MachineState := s₀.setMem 2968#64 (replaceByte (s₀.getMem 2968#64) 1 (extractByte (s₀.getMem 224#64) 3))
  have hmMid : ∀ a : Word, sMid.getMem a =
      if a = 2968#64 then replaceByte (s₀.getMem 2968#64) 1 (extractByte (s₀.getMem 224#64) 3)
      else s₀.getMem a := fun a => by
    dsimp only [sMid]
    by_cases ha : a = 2968#64
    · subst ha; rw [if_pos rfl, MachineState.getMem_setMem_eq]
    · rw [if_neg ha, MachineState.getMem_setMem_ne ha]
  have hmWMid : ∀ a : Word, sW.getMem a =
      if a = 224#64 then replaceByte (sMid.getMem 224#64) 3 0#8 else sMid.getMem a := fun a => by
    by_cases ha : a = 224#64
    · subst ha; simp [hmemW, hmMid]
    · simp [hmemW, hmMid, ha]
  have hgb1 := getByte_replaceByte_single s₀ sMid 2968#64 1 (by decide)
    (extractByte (s₀.getMem 224#64) 3) (by decide) (by decide) hmMid
  have hgb2 := getByte_replaceByte_single sMid sW 224#64 3 (by decide) 0#8 (by decide) (by decide) hmWMid
  have hsigW : SigBytesAt sW (CarryPublicWire.widen w) := by
    refine sigBytesAt_widen s₀ sW w (PublicInit.initialState_verify_pubBytes msg pk w) (PublicInit.initialState_verify_pad msg pk w) ?_ ?_ ?_
    · rw [hgb2 2969#64, if_neg (by decide), hgb1 2969#64, if_pos (by decide)]; rfl
    · rw [hgb2 227#64, if_pos (by decide)]
    · intro j hjP hne147 hne2889
      rw [hgb2, if_neg, hgb1, if_neg]
      · intro heq
        have hv := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega)] at hv
        have h2969 : ((2968#64 : Word) + BitVec.ofNat 64 1).toNat = 2969 := by decide
        omega
      · intro heq
        have hv := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega)] at hv
        have h227 : ((224#64 : Word) + BitVec.ofNat 64 3).toNat = 227 := by decide
        omega
  have hselW : SelTableAt sW := (PublicInit.initialState_verify_sel msg pk w).of_getMem_eq (fun a ha => by
    rw [hmemW a, if_neg, if_neg]
    · intro h; subst h; unfold SEL_LO at ha; revert ha; decide
    · intro h; subst h; unfold SEL_LO at ha; revert ha; decide)
  have hpkW : ∀ k < 2, sW.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64 := fun k hk => by
    rw [hmemW, if_neg, if_neg]
    · exact PublicInit.initialState_verify_pk msg pk w k hk
    · interval_cases k <;> decide
    · interval_cases k <;> decide
  have hmsgW : ∀ k < 4, sW.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64 := fun k hk => by
    rw [hmemW, if_neg, if_neg]
    · exact PublicInit.initialState_verify_msg msg pk w k hk
    · interval_cases k <;> decide
    · interval_cases k <;> decide
  exact ⟨sW, Steps.of_eq (hst0.trans hstW) rfl rfl, hpcW, hspW, hselW, hsigW, hpkW, hmsgW⟩

end ShrincsGolfCandidate.Bgs4.CarryMachine.PublicWiden
