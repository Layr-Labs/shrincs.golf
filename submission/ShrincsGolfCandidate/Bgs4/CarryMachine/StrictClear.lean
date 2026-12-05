import ShrincsGolfCandidate.Bgs4.CarryMachine.StrictRead

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.StrictGate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook HMsgCarry
open Machine.Rv Machine.Base
open CarryMachine.Images CarryMachine.GateData CarryMachine.GateBits
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

shrincs_block clearSym := symRun {} (block 14 4) 0x1000#64 8
theorem clearIndep : allPcIndep (block 14 4) = true := rfl
theorem clearPres : regFilePreserved [.x7] clearSym.res.st.regs = true := rfl

def clearState (s : MachineState) : MachineState :=
  clearSym.res.st.toState s (clearSym.res.pc.eval s + (PC 14-0x1000#64))

theorem extend8_inj (a b : BitVec 8) : a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (fun (v : BitVec 64) => v.getLsbD i) h
    simpa [BitVec.zeroExtend_eq_setWidth,BitVec.getLsbD_setWidth,hi,show i < 64 by omega] using this
  · rintro rfl; rfl

theorem clear_spec (cache : TopCache.Table) (ans : BitVec 256) (s : MachineState)
    (hpc : s.pc = PC 14) (h5 : s.getReg .x5 = ADDR_DIG) (h7 : s.getReg .x7 = hMsgW1 ans)
    (h6 : s.getReg .x6 = (selectedByte (TopCache.halves cache) ans).zeroExtend 64)
    (h28 : s.getReg .x28 = (answerByte ans).zeroExtend 64) :
    Steps signImage s 4 4 (clearState s) ∧
      (clearState s).pc = (if answerByte ans = selectedByte (TopCache.halves cache) ans then PC 18 else PC 19) ∧
      RegsPreserved [.x7] s (clearState s) ∧
      (∀ a, (clearState s).getMem a = if a = ADDR_DIG+8#64 then hMsgW1 (setByte ans 0) else s.getMem a) := by
  have hob : clearSym.res.obligs s := by
    simp only [Result.obligs,clearSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h5]
    decide
  have hs := symRun_reloc clearSym clearIndep (CodeAt.sub codeAt 14 4 (by decide)) s hpc hob
  refine ⟨hs,?_,SymState.regsPreserved clearPres s _,?_⟩
  · simp only [clearState,SymState.toState_pc,clearSym.res,E.eval,CmpOp.eval,h6,h28]
    by_cases he : answerByte ans = selectedByte (TopCache.halves cache) ans
    · have hw : (selectedByte (TopCache.halves cache) ans).zeroExtend 64 = (answerByte ans).zeroExtend 64 := by rw [he]
      simp only [bne,hw,beq_self_eq_true,Bool.not_true,ite_false,if_pos he]
      decide
    · have hw : (selectedByte (TopCache.halves cache) ans).zeroExtend 64 ≠ (answerByte ans).zeroExtend 64 := by
        intro h; exact he ((extend8_inj _ _).mp h).symm
      simp only [bne,beq_eq_false_iff_ne.mpr hw,Bool.not_false,ite_true,if_neg he]
      decide
  · intro a
    simp only [clearState,SymState.toState_getMem,clearSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h5,h7]
    change (if a = ADDR_DIG+8#64 then ((hMsgW1 ans <<< (8:Nat)) >>> (8:Nat)) else s.getMem a) = _
    rw [← word1_clear]

end ShrincsGolfCandidate.Bgs4.CarryMachine.StrictGate
