import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsStart
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsHighStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyWotsBodies VerifyWotsLoops VerifyWotsStart
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

def selected (l : Fin 4) := pinWord (pin SymState.init .x14 (entryA l)) (entryB l) (radixWord l)
shrincs_block test0 := symRunAux {} (Images.verifyCode.drop 377) 0x15e4 2 (selected 0)
shrincs_block test1 := symRunAux {} (Images.verifyCode.drop 377) 0x15e4 2 (selected 1)
shrincs_block test2 := symRunAux {} (Images.verifyCode.drop 377) 0x15e4 2 (selected 2)
shrincs_block test3 := symRunAux {} (Images.verifyCode.drop 377) 0x15e4 2 (selected 3)

def test : Fin 4→Result := ![test0.res,test1.res,test2.res,test3.res]
theorem checkLow (s : MachineState) (l : Fin 4) (pc:s.pc=0x15e4) (entry:s.getReg .x14=entryA l)
    (tableB:s.getMem (entryB l)=radixWord l) :
    let t:=(test l).toState s
    Steps Images.verifyImage s 2 2 t ∧ t.pc=(if s.getReg .x15=0 then 0x1604 else 0x15ec) ∧
    t.getReg .x14=W (htTargetSum l) ∧ t.mem=s.mem ∧ ∀ r:Reg, r≠.x14 → t.getReg r=s.getReg r := by
  intro t
  have e:(selected l).toState s 0x15e4=s := pinWord_entry (pin_entry (init_entry s pc) entry) tableB
  have image := codeAt_drop Images.verifyImage 0x15e4 377 rfl (by decide)
  have stored : t.mem=s.mem := by
    have re:t.mem=((selected l).toState s 0x15e4).mem := by fin_cases l <;> rfl
    exact re.trans (congrArg MachineState.mem e)
  have regs : ∀ r:Reg, r≠.x14 → t.getReg r=s.getReg r := by
    intro r h;fin_cases l <;> cases r <;> first | exact False.elim (h rfl) | rfl
  have branch : (if (s.getReg .x15 == (0:Word))=true then (0x1604:Word) else 0x15ec) =
        (if s.getReg .x15=0 then 0x1604 else 0x15ec) := by simp
  fin_cases l
  · exact ⟨block_steps test0 image trivial e,branch,rfl,stored,regs⟩
  · exact ⟨block_steps test1 image trivial e,branch,rfl,stored,regs⟩
  · exact ⟨block_steps test2 image trivial e,branch,rfl,stored,regs⟩
  · exact ⟨block_steps test3 image trivial e,branch,rfl,stored,regs⟩

def highEntry (l : Fin 4) := pin (pin (pin (pin SymState.init .x2 VerifyWotsBlocks.sp) .x12 (W (htL l)))
  .x13 (W (htLLo l))) .x16 (slot 0)
shrincs_block high0 := pathRun {} Images.verifyImage 0x166c 31 0x1604 (highEntry 0)
shrincs_block high1 := pathRun {} Images.verifyImage 0x166c 31 0x1604 (highEntry 1)
shrincs_block high2 := pathRun {} Images.verifyImage 0x166c 31 0x1604 (highEntry 2)
shrincs_block high3 := pathRun {} Images.verifyImage 0x166c 31 0x1604 (highEntry 3)

def highProg : Fin 4→Result := ![high0.res,high1.res,high2.res,high3.res]
theorem high_path (l : Fin 4) : pathRun {} Images.verifyImage 0x166c 31 0x1604 (highEntry l)=some (highProg l) := by
  fin_cases l
  · exact high0
  · exact high1
  · exact high2
  · exact high3

theorem run (s : MachineState) (l : Fin 4) (pc:s.pc=0x1604) (sp:s.getReg .x2=VerifyWotsBlocks.sp)
    (len:s.getReg .x12=W (htL l)) (j:s.getReg .x13=W (htLLo l)) (base:s.getReg .x16=slot 0)
    (radix:s.getReg .x10=W (htW l)) :
    let t:=(highProg l).toState s
    Steps Images.verifyImage s 26 26 t ∧ t.pc=0x166c ∧
    t.getReg .x15=s.getMem 0xffea58 ∧ t.getReg .x11=s.getReg .x11 ∧ t.getReg .x14=s.getReg .x14 ∧
    posReg true t (htLLo l) ∧ Fixed true t (htW l) (htL l) ∧ t.mem=s.mem ∧
    t.getReg .x1=s.getReg .x1 ∧ t.getReg .x2=VerifyWotsBlocks.sp := by
  intro t
  have e:(highEntry l).toState s 0x1604=s :=
    pin_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) sp) len) j) base
  have obl:(highProg l).obligs s := by fin_cases l <;> trivial
  have result:=path_steps (high_path l) obl e
  fin_cases l <;>
    exact ⟨result,rfl,VerifyWotsStart.read_limb _,rfl,rfl,rfl,⟨radix,rfl,rfl⟩,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyWotsHighStart
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsHighStart.run
