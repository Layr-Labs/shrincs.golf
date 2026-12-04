import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestCopy
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownPair
namespace ShrincsGolfCandidate.Sparse2928.SignForestCopyTable
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
abbrev W:=BitVec.ofNat 64
def src:Nat:=0xffac98
def dst:Nat:=0xffc498
def word(i:Nat)(k:Fin 3):Word:=W (src+24*i+8*k.val)
def keep(r:Reg):Bool:=r∉[Reg.x1,.x10,.x11,.x12,.x13,.x14,.x15]
def outside(a:Word):=a.toNat<dst ∨ dst+6144≤a.toNat
shrincs_block pre:=pathRun {} Images.signImage 0x2e4c 12 0x1800 (pin SymState.init .x2 0xffa9c0)
shrincs_block ret:=pathRun {} Images.signImage 0x181c 1 0x2e64 (pin SymState.init .x1 0x181c)

structure Output(s t:MachineState):Prop where
  pc:t.pc=0x181c
  regs(r:Reg):keep r=true→t.getReg r=s.getReg r
  copied(i:Fin 256)(k:Fin 3):t.getMem (SignCrownPair.lane i.val k.val)=s.getMem (word i.val k)
  mem(a:Word):outside a→t.getMem a=s.getMem a

theorem run(s:MachineState) (pc:s.pc=0x1800) (sp:s.getReg .x2=0xffa9c0):
    ∃t,Steps Images.signImage s 36875 36875 t ∧ Output s t:=by
  let u:=pre.res.toState s
  have p:=path_steps pre (s:=s) trivial (pin_entry (init_entry s pc) sp)
  have cur:SignWireCopy.Cursor u src dst 6144 0:=⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨v,bytes,finished,copy,frame⟩:=SignForestCopy.copies u src dst 6144 (by decide) (by decide) (by decide) (Or.inl (by decide)) cur 6144 (le_refl _)
  have ra:v.getReg .x1=0x181c:=copy.regs _ rfl
  have path:=path_steps ret (s:=v) trivial (pin_entry (init_entry v (finished.pc.trans (if_pos rfl))) ra)
  refine ⟨_,(p.trans bytes).trans path,rfl,?_,?_,frame⟩
  · intro r hr
    have qualifies:SignWireCopy.keep r=true:=by cases r <;> first | rfl | cases (show false=true from hr)
    have start:u.getReg r=s.getReg r:=by cases r <;> first | rfl | exact sp.symm | cases (show false=true from hr)
    have finish:(ret.res.toState v).getReg r=v.getReg r:=by cases r <;> first | rfl | cases (show false=true from hr)
    exact finish.trans ((copy.regs r qualifies).trans start)
  · intro i k
    have n:24*i.val+8*k.val+8≤6144:=by have:=i.isLt;have:=k.isLt;omega
    have wa:∀(i:Fin 256)(k:Fin 3),(src+(24*i.val+8*k.val))%8=0 ∧ (dst+(24*i.val+8*k.val))%8=0:=by decide +kernel
    have e:=SignWireMemory.copied_word copy (24*i.val+8*k.val) n (wa i k).1 (wa i k).2 (by decide) (by decide)
    change v.getMem (W (dst+24*i.val+8*k.val))=s.getMem (W (src+24*i.val+8*k.val))
    have f:(∀a:Word,u.getMem a=s.getMem a):=fun _=>rfl
    simpa only [Nat.add_assoc] using e.trans (f _)
end ShrincsGolfCandidate.Sparse2928.SignForestCopyTable
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestCopyTable.run
