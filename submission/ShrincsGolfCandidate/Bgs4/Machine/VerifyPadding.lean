import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyPadding

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open Images Rv Base TablesAndCtrs

set_option maxRecDepth 18000

private def gateCode := (verifyCode.drop 820).take 3
shrincs_block gate := symRun {} gateCode 0x1000#64 4
private theorem gateIndependent : allPcIndep gateCode = true := rfl
private theorem gateClob : regFilePreserved [.x5] gate.res.st.regs = true := rfl
private theorem gateFrame : gate.res.st.mem = [] := rfl

private theorem signedByteBit : ∀ b : BitVec 8,
    BitVec.slt (b.signExtend 64) 0#64 = b.getLsbD 7 := by decide +kernel

theorem dispatch (s : MachineState) (pc : s.pc = 0x1cd0#64) :
    ∃ t, Steps verifyImage s 3 3 t ∧
      t.pc = (if (s.getByte 3046#64).getLsbD 7 then VR_PC_ver_fail else 0x1cdc#64) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hc : CodeAt verifyImage 0x1cd0#64 gateCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have ho : gate.res.obligs s := by simp [gate.res,Result.obligs,Oblig.all]
  have hs := symRun_reloc gate gateIndependent hc s pc ho
  let t := gate.res.st.toState s (gate.res.pc.eval s + (0x1cd0#64-0x1000#64))
  refine ⟨t,hs,?_,SymState.regsPreserved gateClob s _,SymState.memEq_of_nil gateFrame s _⟩
  have hb : (s.getByte 3046#64).getLsbD 7 = (extractByte (s.getMem 3040#64) 6).getLsbD 7 := rfl
  simp only [t,SymState.toState_pc,gate.res,E.eval,Addr.eval,BinOp.eval,UnOp.eval,CmpOp.eval,
    LoadKind.fromWord,signedByteBit,hb]
  split <;> rfl

private theorem jumpZero {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

theorem startOK (s : MachineState) (pc : s.pc=0x1cd0#64) (clear : (s.getByte 3046#64).getLsbD 7 = false) :
    ∃ t, Steps verifyImage s 97 142 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ CCapTableAt t ∧ HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧ MemEqOutside initTablesMem s t := by
  obtain ⟨u,hs,hu,hr,hm⟩ := dispatch s pc
  simp only [clear,Bool.false_eq_true,↓reduceIte] at hu
  have hc : CodeAt verifyImage 0x1cdc#64 [(verifyCode[823]!) ] :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hf := CodeAt.fetch_at hc 0 (verifyCode[823]!) rfl u (by simpa using hu)
  have w : decodeInstruction (verifyCode[823]!) = some (.base (.JAL .x0 0x1ff828#21)) := by rfl
  rw [w] at hf
  have jump := jumpZero hf
  let v := u.setPC (u.pc + signExtend21 0x1ff828#21)
  have hpc : v.pc=VR_PC_init_tables := by
    change u.pc + signExtend21 0x1ff828#21 = _
    rw [hu]; decide
  obtain ⟨t,hinit,ht,hcap,hparams,hregs,hmem⟩ := initTables_spec codeAt_initTables_verify v hpc
  refine ⟨t,Steps.of_eq ((hs.trans jump).trans hinit) rfl rfl,?_,hcap,hparams,?_,?_⟩
  · rw [ht,show v.getReg .x1 = u.getReg .x1 from MachineState.getReg_setPC,hr .x1 (by decide)]
  · intro reg hreg
    rw [hregs reg hreg,show v.getReg reg=u.getReg reg from MachineState.getReg_setPC]
    exact hr reg (fun h => hreg (by simpa [initTablesClob] using (Or.inl (List.mem_singleton.mp h) : reg = .x5 ∨ reg = .x6 ∨ reg = .x7)))
  · intro a ha
    rw [hmem a ha,show v.getMem a=u.getMem a from MachineState.getMem_setPC,hm a]

end ShrincsGolfCandidate.Bgs4.Machine.VerifyPadding
