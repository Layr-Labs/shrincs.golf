import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHeadFrame
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestRows
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme Images
open TablesAndCtrs SigMem CodebookHelpers VerTree Security.FiniteTable VerifyProof WidthVerifyInterface WidthVerifyForest
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
open private vrBlkHMsgChk vrBlkBgsInit vrBlkFail vrIndepHMsgChk vrIndepBgsInit vrIndepFail vrPresHMsgChk vrPresBgsInit vrMemNilHMsgChk vrMemNilBgsInit hMsgW0_shr27 decodeHMsg_fields RanksAt memEq_jal regs_jal from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
theorem fail (s : MachineState) (hpc : s.pc = VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps WidthImages.verifyImage s 2 2 t ∧
      fetch WidthImages.verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt WidthImages.verifyImage VR_PC_ver_fail vrBlkFail := by
    exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hst : Steps WidthImages.verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (VR_PC_ver_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 320) := by
    simp only [t, SymState.toState_pc, vrSymFail.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ver_fail 8#64
  have hecall : verifyTopCode[320]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · change fetch WidthImages.verifyImage (initialMachine.setPC t.pc)=_
    rw [htpc];rfl
  · simp [t, vrSymFail.res, RegFile.get, E.eval]
  · simp [t, vrSymFail.res, RegFile.get, E.eval]


def Decoded (s : MachineState) (sig : WidthWire.Short) (pk : PublicKey) (raw : BitVec 256) (t : MachineState) : Prop :=
  match decodeHMsg raw with
  | none => fetch WidthImages.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1#64 ∧ t.getReg .x10=1#64
  | some gd => t.pc=VR_PC_ver_bgs_layer ∧ t.getReg .x2=s.getReg .x2 ∧ t.getReg .x4=BitVec.ofNat 64 gd.pos.toNat ∧
      t.getReg .x8=BitVec.ofNat 64 (BGS_R-1) ∧ t.getReg .x20=0#64 ∧ t.getReg .x27=hMsgW1 raw ∧ HtInputs sig pk [] t ∧ Tables raw t

theorem decode (sig : WidthWire.Short) (pk : PublicKey) (mAns : BitVec 256) (sH : MachineState)
    (hpcH : sH.pc=0x1074#64) (hdigH : WidthVerifyHash.DigValid mAns sH)
    (v : HtInputs sig pk [] sH) (cc : CCapTableAt sH) (dp : BgsDpTableAt sH) :
    ∃ k c t,k≤134 ∧ c≤188 ∧ Steps WidthImages.verifyImage sH k c t ∧ Decoded sH sig pk mAns t := by
  have hjalCh_code : verifyTopCode[29]? = some 0x07d000ef#32 := rfl
  have hsubChk : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 30)) vrBlkHMsgChk :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hjalEr_code : verifyTopCode[31]? = some 0x109000ef#32 := rfl
  have hsubInit : CodeAt WidthImages.verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 32)) vrBlkBgsInit :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hdig0 : sH.getMem ADDR_DIG = hMsgW0 mAns := by
    have h := hdigH 0 (by decide); simp at h; exact h
  have hdig1 : sH.getMem (ADDR_DIG + 8#64) = hMsgW1 mAns := by
    have h := hdigH 1 (by decide); simp at h; exact h
  have hdig2 : sH.getMem (ADDR_DIG + 16#64) = hMsgW2 mAns := by
    have h := hdigH 2 (by decide); simp at h; exact h
  have hdig3 : sH.getMem (ADDR_DIG + 24#64) = hMsgW3 mAns := by
    have h := hdigH 3 (by decide); simp at h; exact h
  -- jal check_hmsg (1 step) + check_hmsg (≤ 35 steps)
  have hfJalCh : fetch WidthImages.verifyImage sH = some (.base (.JAL .x1 0x87c#21)) := by
    change fetch WidthImages.verifyImage (initialMachine.setPC sH.pc)=_
    rw [hpcH];rfl
  have hstJalCh := Steps.of_jal_ra hfJalCh
  set sC0 := (sH.setReg .x1 (sH.pc + 4#64)).setPC (sH.pc + signExtend21 0x87c#21) with hsC0_def
  have hpcC0 : sC0.pc = VR_PC_bgs_check_hmsg := by
    change sH.pc + signExtend21 0x87c#21 = _; rw [hpcH]; decide
  have hsC0_ra : sC0.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by
    rw [hsC0_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
  have hmemC0 : ∀ a, sC0.getMem a = sH.getMem a := memEq_jal sH _ _
  obtain ⟨kCh, cCh, sC1, hkCh, hcCh, hstCh, hpcC1, hsC1_a0, hregsCh, hmemCh⟩ :=
    bgsCheckHMsg_spec (CodeAt.of_take (by decide) (by decide) (by decide) rfl : CodeAt WidthImages.verifyImage VR_PC_bgs_check_hmsg bgsCheckHMsgCode) mAns sC0 hpcC0
      (by rw [hmemC0]; exact hdig0) (by rw [hmemC0]; exact hdig2) (by rw [hmemC0]; exact hdig3)
  have hpcC1' : sC1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by rw [hpcC1, hsC0_ra]; decide
  -- HMsgChk (1 step): beqz a0, ver_fail
  have hstChk : Steps WidthImages.verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (0x1000#64 + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) with hs7_def
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = sH.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans ((hmemCh a).trans (hmemC0 a))
  have hChkAll : Steps WidthImages.verifyImage sH (1 + kCh + 1) (1 + cCh + 1) s7 :=
    Steps.of_eq ((hstJalCh.trans hstCh).trans hstChk) (by omega) (by omega)
  cases hdm : decodeHMsg mAns with
  | none =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 0#64 := by simpa using hsC1_a0
    have hpc7 : s7.pc = VR_PC_ver_fail := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        beq_self_eq_true, ↓reduceIte]
      decide
    obtain ⟨t,path,halt,status,out⟩ := fail s7 hpc7
    refine ⟨_,_,t,by omega,by omega,hChkAll.trans path,?_⟩
    simpa only [Decoded,hdm] using And.intro halt (And.intro status out)
  | some gd =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by simpa using hsC1_a0
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 31) := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      decide
    -- jal extract_ranks (1 step) + extract_ranks (88 steps, 142 cycles)
    have hfJalEr : fetch WidthImages.verifyImage s7 = some (.base (.JAL .x1 0x908#21)) := by
      change fetch WidthImages.verifyImage (initialMachine.setPC s7.pc)=_
      rw [hpc7];rfl
    have hstJalEr := Steps.of_jal_ra hfJalEr
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x908#21) with hs8_def
    have hpc8 : s8.pc = VR_PC_bgs_extract_ranks := by
      change s7.pc + signExtend21 0x908#21 = _; rw [hpc7]; decide
    have hs8_ra : s8.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by
      rw [hs8_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc7]; decide
    have hmem8 : ∀ a, s8.getMem a = sH.getMem a := fun a => (memEq_jal s7 _ _ a).trans (hmem7 a)
    obtain ⟨s9, hst9, hpc9, hranks9, hregs9, hmem9⟩ :=
      bgsExtractRanks_spec (CodeAt.of_take (by decide) (by decide) (by decide) rfl : CodeAt WidthImages.verifyImage VR_PC_bgs_extract_ranks bgsExtractRanksCode) mAns s8 hpc8
        (by rw [hmem8]; exact hdig2) (by rw [hmem8]; exact hdig3)
    have hpc9' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by rw [hpc9, hs8_ra]; decide
    -- BgsInit (7 steps)
    have hstInit : Steps WidthImages.verifyImage s9 7 7 _ :=
      symRun_reloc vrSymBgsInit vrIndepBgsInit hsubInit s9 hpc9' trivial
    set s10 := vrSymBgsInit.res.st.toState s9
      (vrSymBgsInit.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 32) - 0x1000#64)) with hs10_def
    have hregs10 : RegsPreserved [.x4, .x5, .x6, .x8, .x20, .x27] s9 s10 :=
      SymState.regsPreserved vrPresBgsInit s9 _
    have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilBgsInit s9 _
    have hpc10 : s10.pc = VR_PC_ver_bgs_layer := by
      simp only [s10, SymState.toState_pc, vrSymBgsInit.res, E.eval]; decide
    have hm89 : ∀ a : Word, (a.toNat < 0x1330 ∨ 0x1340 ≤ a.toNat) → s9.getMem a = sH.getMem a :=
      fun a ha => (hmem9 a (fun rng hrng => by
        simp only [bgsExtractRanksMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
        subst hrng; exact ha)).trans (hmem8 a)
    have hdig9_0 : s9.getMem 4672#64 = hMsgW0 mAns := by
      rw [hm89 4672#64 (by decide)]; exact hdig0
    have hdig9_1 : s9.getMem 4680#64 = hMsgW1 mAns := by
      rw [hm89 4680#64 (by decide)]; exact hdig1
    have hsh27 : (27#64 : Word).toNat % 64 = 27 := rfl
    have hs10_4 : s10.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by
      simp only [s10, SymState.toState_getReg, vrSymBgsInit.res, RegFile.get, E.eval, BinOp.eval,
        hdig9_0, hsh27]
      rw [hMsgW0_shr27, (decodeHMsg_fields hdm).1]
    have hs10_27 : s10.getReg .x27 = hMsgW1 mAns := by
      simp only [s10, SymState.toState_getReg, vrSymBgsInit.res, RegFile.get, E.eval, hdig9_1]
    have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 (BGS_R - 1) := by
      simp [s10, vrSymBgsInit.res, RegFile.get, E.eval, BGS_R]
    have hs10_20 : s10.getReg .x20 = 0#64 := by
      simp [s10, vrSymBgsInit.res, RegFile.get, E.eval]
    have hr_H10 : RegsPreserved [.x1, .x4, .x5, .x6, .x7, .x8, .x10, .x11, .x20, .x27, .x28, .x29, .x30,
        .x31] sH s10 := by
      have a : RegsPreserved [.x1, .x5, .x6, .x7, .x10] sH sC1 :=
        (regs_jal sH _ _).trans hregsCh (by decide) (by decide)
      have b : RegsPreserved [.x1, .x5, .x6, .x7, .x10] sH s8 :=
        (a.trans hregs7 (fun _ h => h) (by simp)).trans (regs_jal s7 _ _) (fun _ h => h) (by decide)
      have c : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31] sH s9 :=
        b.trans hregs9 (by decide) (by decide)
      exact c.trans hregs10 (by decide) (by decide)
    have hPreSteps : Steps WidthImages.verifyImage sH (1 + kCh + 1 + 1 + 88 + 7) (1 + cCh + 1 + 1 + 142 + 7) s10 :=
      Steps.of_eq (((hChkAll.trans hstJalEr).trans hst9).trans hstInit) (by omega) (by omega)

    have m : Memory sH s10 := fun a ha =>
      (hmem10 a).trans ((ranksFrame hmem9 a ha).trans (hmem8 a))
    have ⟨cc10,dp10⟩ := lowTables m cc dp
    have ranks : RanksAt mAns s10 := fun idx => by
      unfold MachineState.getHalfword
      rw [hmem10]
      exact hranks9 idx
    refine ⟨_,_,s10,by omega,by omega,hPreSteps,?_⟩
    simp only [Decoded,hdm]
    exact ⟨hpc10,hr_H10 .x2 (by decide),hs10_4,hs10_8,hs10_20,hs10_27,view m v,cc10,dp10,ranks⟩

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHead
