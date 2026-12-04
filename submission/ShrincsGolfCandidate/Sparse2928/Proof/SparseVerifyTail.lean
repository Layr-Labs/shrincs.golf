import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyFront
namespace ShrincsGolfCandidate.Sparse2928.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

shrincs_block inner := symRunAux {} (Images.verifyCode.drop 1210) 0x22e8 15 (pin SymState.init .x2 VerifyHmsg.sp)
shrincs_block outer := symRunAux {} (Images.verifyCode.drop 1450) 0x26a8 12 (pin SymState.init .x2 0xffecb0)
shrincs_block finish := pathRun {} Images.verifyImage 0 4 0x1014 SymState.init

structure Return (s : MachineState) : Prop where
  sp : s.getReg .x2=VerifyHmsg.sp
  innermost : s.getMem 0xffeca8=0x26a8
  outermost : s.getMem 0xfffdf8=0x1014

theorem run (s : MachineState) (pc : s.pc=0x22e8) (saved : Return s) (b : Bool)
    (result : s.getReg .x10=if b then 1 else 0) :
    ∃ k c t,Steps Images.verifyImage s k c t ∧ k≤32 ∧ c≤32 ∧ fetch Images.verifyImage t=some (.base .ECALL) ∧
      t.getReg .x5=1 ∧ t.getReg .x10=if b then 0 else 1 := by
  have a:=block_steps inner (codeAt_drop Images.verifyImage 0x22e8 1210 rfl (by decide)) trivial (pin_entry (init_entry s pc) saved.sp)
  let u:=inner.res.toState s
  have pc2 : u.pc=0x26a8 := by
    change ((s.getMem 0xffeca8) &&& ~~~(1#64))=_
    rw [saved.innermost];rfl
  have sp2 : u.getReg .x2=0xffecb0:=rfl
  have bb:=block_steps outer (codeAt_drop Images.verifyImage 0x26a8 1450 rfl (by decide)) trivial (pin_entry (init_entry u pc2) sp2)
  let v:=outer.res.toState u
  have pc3 : v.pc=0x1014 := by
    change ((s.getMem 0xfffdf8) &&& ~~~(1#64))=_
    rw [saved.outermost];rfl
  have f:=path_steps finish (s:=v) trivial (init_entry v pc3)
  refine ⟨_,_,_,(a.trans bb).trans f,by decide +kernel,by decide +kernel,path_ecall finish trivial rfl,rfl,?_⟩
  change (if (s.getReg .x10).ult 1 then (1 : Word) else 0)=_
  rw [result];cases b <;> rfl

end ShrincsGolfCandidate.Sparse2928.VerifyTail
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyTail.run
