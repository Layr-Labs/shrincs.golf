import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafStore
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardData
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb
set_option maxRecDepth 15000
set_option maxHeartbeats 650000
abbrev W := BitVec.ofNat 64
def lane (i k:Nat):Word:=W (0xffac98+24*i+8*k)
shrincs_block get := pathRun {} Images.signImage 0x1998 8 0x1978 (pin SymState.init .x2 sp)
shrincs_block put := symRunAux {noAlias:=true} (Images.signCode.drop 614) 0x1998 7 (pin SymState.init .x2 sp)
def off (k:Fin 3):Addr:=⟨some (.reg .x11),W (8*k.val)⟩
def go (i n:Nat):Word:=if i+1=n then 0x180c else 0x19b4
def held (r:Reg):= !([Reg.x10,.x11,.x12,.x13,.x18,.x23].contains r)
def foreign (a:Word) (i:Nat):=∀ q:Fin 3,a≠lane i q.val
private theorem target (i:Fin 256):0xffac98+((W i.val <<< (5:Nat))-(W i.val <<< (3:Nat)))=lane i.val 0:=by revert i;decide +kernel
private theorem plus (i:Fin 256) (j:Fin 3):lane i.val 0+W (8*j.val)=lane i.val j.val:=by revert i j;decide +kernel
private theorem stored (s:MachineState) (j:Fin 3):(put.res.toState s).getMem ((off j).eval s)=
    if j.val=0 then s.getReg .x13 else if j.val=1 then s.getReg .x12 else s.getReg .x10:=by
  fin_cases j
  · exact Result.toState_getMem_of_read put.res s (cfg:={}) (k:=off 0) rfl trivial
  · exact Result.toState_getMem_of_read put.res s (cfg:={}) (k:=off 1) rfl trivial
  · exact Result.toState_getMem_of_read put.res s (cfg:={}) (k:=off 2) rfl trivial
theorem run (s:MachineState) (who:Fin 256) (count:Fin 257) (x:Node129)
    (pc:s.pc=0x1978) (sp0:s.getReg .x2=sp) (idx:s.getReg .x18=W who.val) (n:s.getMem 0xffaa20=W count.val)
    (reader:s.getMem 0xffaa00=0xffdf98) (value:SignGuardParents.atNode s 0 x):
    ∃ t,Steps Images.signImage s 15 15 t ∧ t.pc=go who.val count.val ∧
      t.getReg .x18=W (who.val+1) ∧ t.getReg .x23=0xffdf98 ∧
      (∀ q:Fin 3,t.getMem (lane who.val q.val)=SignGuardPair.which x q) ∧
      (∀ r,held r=true→t.getReg r=s.getReg r) ∧ ∀ a,foreign a who.val→t.getMem a=s.getMem a:=by
  let u:=get.res.toState s
  have init:=path_steps get (s:=s) trivial (pin_entry (init_entry s pc) sp0)
  have ptr:u.getReg .x11=lane who.val 0:=by
    change ((s.getReg .x18 <<< (5:Nat))-(s.getReg .x18 <<< (3:Nat)))+(0xffac98:Word)=_
    rw [idx,BitVec.add_comm,target]
  have point (k:Fin 3):(off k).eval u=lane who.val k.val:=(congrArg (fun a:Word=>a+W (8*k.val)) ptr).trans (plus who k)
  have ok:put.res.obligs u:=by
    simp only [Result.obligs,put.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    clear * - who;revert who;decide +kernel
  let t:=put.res.toState u
  have frame (w:Word) (no:foreign w who.val):t.getMem w=s.getMem w:=by
    apply Result.toState_getMem_frame put.res u w
    intro e hw
    simp only [put.res,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with eq|eq|eq <;> subst e
    · exact (point 0) ▸ no 0
    · exact (point 1) ▸ no 1
    · exact (point 2) ▸ no 2
  have steps:=block_steps put (codeAt_drop Images.signImage 0x1998 614 rfl (by decide)) (s:=u) ok (pin_entry (init_entry u rfl) rfl)
  have next:t.getReg .x18=W (who.val+1):=by change s.getReg .x18+1=_;rw [idx];exact (BitVec.ofNat_add who.val 1).symm
  have delim:t.getReg .x10=W count.val:=n
  have pg:t.pc=if (t.getReg .x18==t.getReg .x10) then 0x180c else 0x19b4:=rfl
  refine ⟨t,init.trans steps,?_,next,reader,?_,?_,frame⟩
  · rw [pg,next,delim,go]
    have eq:W (who.val+1)=W count.val ↔ who.val+1=count.val:=by
      constructor
      · intro h;have e:=congrArg BitVec.toNat h
        simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show who.val+1<2^64 by omega),Nat.mod_eq_of_lt (show count.val<2^64 by omega)] using e
      · exact congrArg W
    simp [eq]
  · intro q
    apply (congrArg t.getMem (point q).symm).trans ((stored u q).trans ?_)
    fin_cases q
    · exact value 0
    · exact value 1
    · exact value 2
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact sp0.symm | rfl
end ShrincsGolfCandidate.Sparse2928.SignOwnerStore
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerStore.run
