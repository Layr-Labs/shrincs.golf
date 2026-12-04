import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardPair
namespace ShrincsGolfCandidate.Sparse2928.SignGuardTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open SignGuardPair
set_option maxRecDepth 15000
set_option maxHeartbeats 650000
shrincs_block write := symRunAux {} (Images.signCode.drop 860) 0x1d70 5 SymState.init
private def adr (off:Word):Addr:=⟨some (.reg .x31),off⟩
abbrev W (x:Nat):Word:=BitVec.ofNat 64 x
private theorem location (i:Fin 16) (k:Fin 3):lane i.val 0+W (8*k.val)=lane i.val k.val:=by revert i k;decide +kernel
private theorem valid (i:Fin 16):
    accessValid (lane i.val 0+16) 8=true ∧ accessValid (lane i.val 0+8) 8=true ∧ accessValid (lane i.val 0+0) 8=true:=by
  revert i;decide +kernel
private theorem copied (s:MachineState) (k:Fin 3):
    (write.res.toState s).getMem ((adr (W (8*k.val))).eval s)=(if k.val=0 then s.getReg .x10 else if k.val=1 then s.getReg .x11 else s.getReg .x12):=by
  fin_cases k
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=adr 0) rfl trivial
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=adr 8) rfl trivial
  · exact Result.toState_getMem_of_read write.res s (cfg:={}) (k:=adr 16) rfl trivial
private theorem advance (i:Fin 16):W i.val+1=W (i.val+1):=by revert i;decide +kernel
private theorem jump (i:Fin 16) (n:Fin 17):
    (if W (i.val+1)==W n.val then (0x1e4c:Word) else 0x1d84)=(if i.val+1=n.val then 0x1e4c else 0x1d84):=by
  revert i n;decide +kernel
structure Output (s t:MachineState) (i n:Nat) (x:Node129):Prop where
  pc:t.pc=if i+1=n then 0x1e4c else 0x1d84
  idx:t.getReg .x17=W (i+1)
  words (k:Fin 3):t.getMem (lane i k.val)=which x k
  regs (r:Reg):r≠.x17→t.getReg r=s.getReg r
  mem (a:Word):(∀ k:Fin 3,a≠lane i k.val)→t.getMem a=s.getMem a

theorem run (s:MachineState) (i:Fin 16) (n:Fin 17) (x:Node129) (pc:s.pc=0x1d70)
    (ptr:s.getReg .x31=lane i.val 0) (idx:s.getReg .x17=W i.val) (count:s.getReg .x16=W n.val)
    (low:s.getReg .x10=x.1) (high:s.getReg .x11=x.2.1) (top:s.getReg .x12=topBit64 x.2.2):
    ∃ t,Steps Images.signImage s 5 5 t ∧ Output s t i.val n.val x:=by
  have ok:write.res.obligs s:=by
    simp only [Result.obligs,write.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    exact valid i
  have f:=block_steps write (codeAt_drop Images.signImage 0x1d70 860 rfl (by decide)) ok (init_entry s pc)
  let t:=write.res.toState s
  have atLane (k:Fin 3):(adr (W (8*k.val))).eval s=lane i.val k.val:=
    (congrArg (fun a:Word=>a+W (8*k.val)) ptr).trans (location i k)
  refine ⟨t,f,?_,?_,?_,?_,?_⟩
  · change (if s.getReg .x17+1==s.getReg .x16 then (0x1e4c:Word) else 0x1d84)=_
    rw [idx,count,advance,jump]
  · change s.getReg .x17+1=_;rw [idx,advance]
  · intro k
    exact (congrArg t.getMem (atLane k).symm).trans ((copied s k).trans (by fin_cases k;exact low;exact high;exact top))
  · intro r hr;cases r <;> first | rfl | contradiction
  · intro a out
    apply Result.toState_getMem_frame
    intro z hz
    simp only [write.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (atLane 2)▸out 2
    · exact (atLane 1)▸out 1
    · exact (atLane 0)▸out 0
end ShrincsGolfCandidate.Sparse2928.SignGuardTip
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardTip.run
