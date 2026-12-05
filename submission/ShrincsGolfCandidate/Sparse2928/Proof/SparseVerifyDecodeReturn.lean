import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeMatrixFrame
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeFrame VerifyDecodeDivWord
set_option maxRecDepth 12000
set_option maxHeartbeats 650000
shrincs_block success := symRunAux {} (Images.verifyCode.drop 262) 0x1418 1 SymState.init
shrincs_block restore := symRunAux {} (Images.verifyCode.drop 263) 0x141c 11 (pin (pin SymState.init .x2 0xffea00) .x1 0x20f4)

theorem ready_return (s : MachineState) (pc:s.pc=0x141c) (sp:s.getReg .x2=0xffea00) (ret:s.getReg .x1=0x20f4) :
    Steps Images.verifyImage s 11 11 (restore.res.toState s) :=
  block_steps restore (codeAt_drop Images.verifyImage 0x141c 263 rfl (by decide)) trivial (pin_entry (pin_entry (init_entry s pc) sp) ret)
theorem yes (s : MachineState) (pc:s.pc=0x1418) : Steps Images.verifyImage s 1 1 (success.res.toState s) :=
  block_steps success (codeAt_drop Images.verifyImage 0x1418 262 rfl (by decide)) trivial (init_entry s pc)

abbrev preserved (r : Reg) := r∈[Reg.x1,.x2,.x3,.x4,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
structure ABI (s t : MachineState) : Prop where
  pc : t.pc=0x20f4
  regs : ∀ r,preserved r → t.getReg r=s.getReg r
  mem : ∀ a,outside a → t.getMem a=s.getMem a

theorem output (s t : MachineState) (frame:Frame s t) (sp:s.getReg .x2=0xffea70)
    (ret:s.getReg .x1=0x20f4) : ABI s (restore.res.toState t) := by
  have returns : (restore.res.toState t).getReg .x1=s.getReg .x1 := ret.symm
  have callee (i : Fin 9) : (restore.res.toState t).getReg (saved i)=s.getReg (saved i) := by
    apply Eq.trans _ (frame.saves i)
    fin_cases i <;> rfl
  refine ⟨rfl,?_,frame.mem⟩
  intro r hr
  cases r
  · exact False.elim (absurd hr (by decide))
  · exact returns
  · exact sp.symm
  · exact frame.regs .x3 (by decide)
  · exact frame.regs .x4 (by decide)
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact callee 0
  · exact callee 1
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact callee 2
  · exact callee 3
  · exact callee 4
  · exact callee 5
  · exact callee 6
  · exact callee 7
  · exact callee 8
  · exact frame.regs .x25 (by decide)
  · exact frame.regs .x26 (by decide)
  · exact frame.regs .x27 (by decide)
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))
  · exact False.elim (absurd hr (by decide))

theorem accept_frame (s t : MachineState) (f:Frame s t) : Frame s (success.res.toState t) :=
  ⟨f.sp,f.saves,fun r hr => by apply Eq.trans _ (f.regs r hr);cases r <;> first | rfl | exact False.elim (absurd hr (by decide)),f.mem⟩

theorem reject (s : MachineState) (d : BitVec 256) (bad : DigestGate.read d=none)
    (pc:s.pc=0x101c) (sp:s.getReg .x2=0xffea70) (ret:s.getReg .x1=0x20f4)
    (buf:s.getReg .x10=0xffeae8) (mem:VerifyDecodeGate.words s d) (table:VerifyDecodeGate.Constants s) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤151 ∧ c≤151 ∧ ABI s t ∧ t.getReg .x10=0 := by
  obtain ⟨k,c,u,steps,kb,cb,f,cases⟩:=VerifyDecodeGate.run s d pc sp buf mem table
  have no : ¬(DigestGate.decode d).isSome := by
    intro h
    unfold DigestGate.read at bad
    cases eq : DigestGate.decode d with
    | none => simp [eq] at h
    | some a => simp [eq] at bad
  rw [if_neg no] at cases
  have ff:=guard (load s) f
  have r1: u.getReg .x1=0x20f4 :=(ff.regs .x1 (by decide)).trans ret
  exact ⟨_,_,_,steps.trans (ready_return u cases.1 ff.sp r1),by omega,by omega,output s u ff sp ret,cases.2⟩
end ShrincsGolfCandidate.Sparse2928.VerifyDecodeReturn
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeReturn.reject
