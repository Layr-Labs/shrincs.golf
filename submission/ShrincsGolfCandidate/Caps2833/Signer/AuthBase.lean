import ShrincsGolfCandidate.Caps2833.Signer.AuthLoop
import ShrincsGolfCandidate.Caps2833.Signer.SignParamMemory

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev firstSlot (r:Bool) (k:Fin 4):= ((List.range k.val).map fun i=>(params r i).height).sum
abbrev hhAddress (r:Bool)(k:Fin 4):=address (HHBASE_offset+4*layer r k)
abbrev authSetup (s:MachineState):=b1838 (b1834 (b1818 s))
theorem room (r:Bool)(k:Fin 4): firstSlot r k+(params r k.val).height≤38 ∧ 0<(params r k.val).height:=by decide +revert +kernel

theorem capacity_set (s:MachineState) (r:Bool) (k:Fin 4) (rom:rodata s):
    (s.getWord32 (hhAddress r k)).signExtend 64=.ofNat 64 (firstSlot r k):=by
  have av:(s.getWord32 (hhAddress r k)).toNat=firstSlot r k:=(layout_loaded rom r k).2.2.2.2.2.2
  have val:s.getWord32 (hhAddress r k)=.ofNat 32 (firstSlot r k):=by
    apply BitVec.eq_of_toNat_eq;rw [av,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have b:=(room r k).1;omega)]
  rw [val];cases r <;>fin_cases k <;>decide +kernel

theorem point (s:MachineState) (r:Bool) (k:Fin 4) (pc:s.pc=0x1818#64)
    (sp:s.getReg .x2=0xdffd90#64) (rt:s.getMem (0xdffd90#64+16#64)=if r then 1#64 else 0#64)
    (layer:s.getReg .x8=.ofNat 64 k.val):
    Steps signImage s 7 7 (b1818 s) ∧ (b1818 s).pc=0x1834#64 ∧ (b1818 s).getReg .x10=hhAddress r k ∧
        (∀a,(b1818 s).getMem a=s.getMem a):=by
  refine ⟨b1818_steps s pc (by simp [Result.obligs,b1818Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp] <;>decide),rfl,?_,fun _=>rfl⟩
  change ((s.getMem (s.getReg .x2+16#64) <<< 4)+0xffc514#64)+(s.getReg .x8 <<< 2)=_
  rw [sp,rt,layer];cases r <;>fin_cases k <;>decide +kernel

theorem fetch_index (s:MachineState)(r:Bool)(k:Fin 4)(pc:s.pc=0x1834#64)
    (addr:s.getReg .x10=hhAddress r k) (v:(s.getWord32 (hhAddress r k)).signExtend 64=.ofNat 64 (firstSlot r k)):
    Steps signImage s 1 1 (b1834 s) ∧ (b1834 s).pc=0x1838#64 ∧ (b1834 s).getReg .x10=.ofNat 64 (firstSlot r k):=by
  have zr(a:Word):a+signExtend12 0#12=a:=by rw [show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
  have span:accessValid (hhAddress r k) 4=true:=by cases r <;>fin_cases k <;>decide +kernel
  refine ⟨b1834_steps s pc (by rw [zr,addr];exact span),by change s.pc+4=_;rw [pc];rfl,?_⟩
  change LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w=_
  rw [zr,addr];exact v

theorem cursors (s:MachineState)(pc:s.pc=0x1838#64) (j w:Nat) (pos:s.getReg .x12=.ofNat 64 j)
    (base:s.getReg .x10=.ofNat 64 w) : Steps signImage s 5 5 (b1838 s) ∧ (b1838 s).pc=0x184c#64 ∧ CopyRegisters (b1838 s) j w:=
   ⟨b1838_steps s pc (by trivial),rfl,pos,base,rfl,rfl,rfl,rfl⟩

theorem setup (s:MachineState) (r:Bool) (k:Fin 4) (j:Nat) (pc:s.pc=0x1818#64)
    (sp:s.getReg .x2=0xdffd90#64) (rt:s.getMem (0xdffd90#64+16#64)=if r then 1#64 else 0#64)
    (layer:s.getReg .x8=.ofNat 64 k.val) (pos:s.getReg .x12=.ofNat 64 j) (rom:rodata s):
    let t:=authSetup s
    Steps signImage s 13 13 t ∧ t.pc=0x184c#64 ∧ CopyRegisters t j (firstSlot r k) ∧ t.getReg .x2=s.getReg .x2 ∧
      (∀a,t.getMem a=s.getMem a):=by
  obtain ⟨one,pc1,addr,frame⟩:=point s r k pc sp rt layer
  have eq:(b1818 s).getWord32 (hhAddress r k)=s.getWord32 (hhAddress r k):=by unfold MachineState.getWord32;rw [frame]
  obtain ⟨two,pc2,base⟩:=fetch_index _ r k pc1 addr (by rw [eq];exact capacity_set s r k rom)
  obtain ⟨three,pc3,regs⟩:=cursors _ pc2 j _ (show (b1834 (b1818 s)).getReg .x12=_ from pos) base
  exact ⟨(one.trans two).trans three,pc3,regs,rfl,fun _=>rfl⟩
#print axioms setup
end ShrincsGolfCandidate.Caps2833.Signer.Heap
