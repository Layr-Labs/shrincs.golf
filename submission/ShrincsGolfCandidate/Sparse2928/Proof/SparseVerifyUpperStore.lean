import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperEnter

namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open VerifyWotsDigitStep VerifyUpperOpen
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

def arrayBase : Word := 0xffe5f8
def slot (j : Nat) : Word := arrayBase+nodeOffset j
def storePin := pin SymState.init .x24 arrayBase
shrincs_block store := symRunAux {} (Images.verifyCode.drop 854) 0x1d58 6 storePin

shrincs_block jump := symRunAux {} (Images.verifyCode.drop 898) 0x1e08 1 SymState.init

theorem link (s : MachineState) (pc : s.pc=0x1e08) :
    Steps Images.verifyImage s 1 1 (s.setPC 0x1d58) := by
  have f : fetch Images.verifyImage s=some (.base (.JAL .x0 (-176))) := by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (Steps.refl _)
  change some (s.setPC (s.pc+0xffffffffffffff50))=_
  rw [pc];rfl

theorem steps (s : MachineState) (j : Fin 22) (pc:s.pc=0x1d58)
    (buf : s.getReg .x24=arrayBase) (off : s.getReg .x7=nodeOffset j.val) :
    Steps Images.verifyImage s 6 6 (store.res.toState s) := by
  apply block_steps store (codeAt_drop Images.verifyImage 0x1d58 854 rfl (by decide)) _ (pin_entry (init_entry s pc) buf)
  simp only [Result.obligs,store.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,off]
  clear s pc buf off; revert j; decide +kernel

theorem mem (s : MachineState) (j : Fin 22) (off : s.getReg .x7=nodeOffset j.val) (a : Word) :
    (store.res.toState s).getMem a =
      if a=slot j.val+16 then s.getReg .x12 else if a=slot j.val+8 then s.getReg .x11
      else if a=slot j.val then s.getReg .x10 else s.getMem a := by
  change memEval s store.res.st.mem a=_
  simp only [store.res,memEval,Addr.eval,E.eval,off]
  have e16 : nodeOffset j.val+0xffe608=slot j.val+16 := by
    exact (by decide +kernel : ∀ j:Fin 22,nodeOffset j.val+0xffe608=slot j.val+16) j
  have e8 : nodeOffset j.val+0xffe600=slot j.val+8 := by
    exact (by decide +kernel : ∀ j:Fin 22,nodeOffset j.val+0xffe600=slot j.val+8) j
  have e0 : nodeOffset j.val+0xffe5f8=slot j.val := BitVec.add_comm _ _
  rw [←e16,←e8,←e0]
  rfl

theorem regs (s : MachineState) (buf:s.getReg .x24=arrayBase) (r : Reg) (h:r∉[Reg.x7,.x14]) :
    (store.res.toState s).getReg r=s.getReg r := by
  cases r <;> first | exact (h (by decide)).elim | exact buf.symm | rfl

theorem progress (s:MachineState) (j : Fin 22) (len:Fin 23) (jr:s.getReg .x14=W j.val)
    (lr:s.getReg .x23=W len.val) :
    let t:=store.res.toState s
    t.getReg .x14=W (j.val+1) ∧ t.pc=(if j.val+1=len.val then 0x1e0c else 0x1d70) := by
  intro t
  have re : t.getReg .x14=s.getReg .x14+1 := rfl
  have pe : t.pc=(if s.getReg .x14+1=s.getReg .x23 then 0x1e0c else 0x1d70) := by
    change store.res.pc.eval s=_
    simp only [store.res,E.eval,BinOp.eval,CmpOp.eval]
    simp
  rw [re,pe,jr,lr]
  clear jr lr;revert j len;decide +kernel

end ShrincsGolfCandidate.Sparse2928.VerifyUpperStore
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperStore.mem
