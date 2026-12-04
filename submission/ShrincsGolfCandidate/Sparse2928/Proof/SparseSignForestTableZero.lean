import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestTableClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownPair
namespace ShrincsGolfCandidate.Sparse2928.SignForestTableZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open SignForestTableClear
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
def zeros(s:MachineState)(n:Nat):=∀ i:Fin 256,i.val<n→∀k:Fin 3,s.getMem (SignCrownPair.lane i.val k.val)=0
def delta(k:Fin 3):Word:=BitVec.ofNat 64 (8*k.val)-16
def box(k:Fin 3):Addr:=⟨some (.reg .x10),delta k⟩
private theorem loc(i:Fin 256)(k:Fin 3):wordAddr i.val+delta k=SignCrownPair.lane i.val k.val:=by revert i k;decide +kernel
private theorem addr(i:Fin 256)(k:Fin 3):(SignCrownPair.lane i.val k.val).toNat=0xffc498+24*i.val+8*k.val:=by revert i k;decide +kernel
private theorem value(s:MachineState)(k:Fin 3):(clearRow.res.toState s).getMem ((box k).eval s)=0:=by
  fin_cases k
  · exact Result.toState_getMem_of_read clearRow.res s (cfg:={}) (k:=box 0) rfl trivial
  · exact Result.toState_getMem_of_read clearRow.res s (cfg:={}) (k:=box 1) rfl trivial
  · exact Result.toState_getMem_of_read clearRow.res s (cfg:={}) (k:=box 2) rfl trivial
theorem one(s:MachineState)(i:Fin 256)(state:Row s i.val)(prev:zeros s i.val):
    ∃t,Steps Images.signImage s 5 5 t ∧ Frame s t ∧ Row t (i.val+1) ∧ zeros t (i.val+1):=by
  have pc:s.pc=0x175c:=state.pc.trans (if_neg (Nat.ne_of_lt i.isLt))
  have allowed:clearRow.res.obligs s:=by
    simp only [Result.obligs,clearRow.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,state.cursor];clear * - i;revert i;decide +kernel
  have path:=block_steps clearRow (codeAt_drop Images.signImage 0x175c 471 rfl (by decide)) allowed (init_entry s pc)
  let t:=clearRow.res.toState s
  have at'(k:Fin 3):(box k).eval s=SignCrownPair.lane i.val k.val:=(congrArg (fun x:Word=>x+delta k) state.cursor).trans (loc i k)
  have fr(a:Word)(no:∀k:Fin 3,a≠SignCrownPair.lane i.val k.val):t.getMem a=s.getMem a:=by
    apply Result.toState_getMem_frame;intro z hz
    simp only [clearRow.res,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (at' 2)▸no 2
    · exact (at' 1)▸no 1
    · exact (at' 0)▸no 0
  refine ⟨t,path,⟨?_,?_⟩,⟨?_,?_,state.stop⟩,?_⟩
  · intro r h;cases r <;> first | rfl | cases (show false=true from h)
  · intro a ha;apply fr;intro k eq;have val:=addr i k;have b:=i.isLt;have d:=k.isLt;rw [eq] at ha;unfold outside at ha;omega
  · change (if !(s.getReg .x10+24==s.getReg .x11) then (0x175c:Word) else 0x1770)=_
    rw [state.cursor,state.stop];clear * - i;revert i;decide +kernel
  · change s.getReg .x10+24=_;rw [state.cursor];clear * - i;revert i;decide +kernel
  · intro j hj k
    by_cases same:j=i
    · subst j;rw [←at'];exact value s k
    · have lt : j.val < i.val := by have ne:j.val≠i.val:=fun e=>same (Fin.ext e);omega
      apply (fr _ ?_).trans (prev j lt k);intro z eq
      have v:=congrArg BitVec.toNat eq;rw [addr,addr] at v;have:=k.isLt;have:=z.isLt;omega

theorem run(s:MachineState)(initial:Row s 0)(n:Nat)(lim:n≤256):
    ∃t,Steps Images.signImage s (5*n) (5*n) t ∧ Frame s t ∧ Row t n ∧ zeros t n:=by
  induction n with
  | zero=>exact ⟨s,Steps.refl s,Frame.refl s,initial,fun _ h=>False.elim (by omega)⟩
  | succ n ih=>
    obtain ⟨t,old,frame,v,z⟩:=ih (by omega)
    obtain ⟨u,extra,g,w,zz⟩:=one t ⟨n,by omega⟩ v z
    exact ⟨u,(old.trans extra).of_eq (by omega) (by omega),frame.trans g,w,zz⟩
end ShrincsGolfCandidate.Sparse2928.SignForestTableZero
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestTableZero.run
