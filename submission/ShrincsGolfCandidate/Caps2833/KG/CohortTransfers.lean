import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode
import ShrincsGolfCandidate.Caps2833.KG.Heap

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open CohortBlock
set_option autoImplicit false
set_option maxHeartbeats 260000

def dest (i : Nat) : Word := .ofNat 64 (0x220000+24*(Cohorts.cohort i).firstLabel)

theorem first (s : MachineState) (i : Fin 5) (pc : s.pc=0x1194#64)
    (offset : s.getReg .x13=BitVec.ofNat 64 (512*i.val)) (stride : s.getReg .x22=24#64) (pool : s.getReg .x9=0x220000#64)
    : let t:=b1194 s
      Steps keygenImage s 6 9 t ∧ t.pc=0x1990#64 ∧ t.getReg .x10=0x160000#64 ∧
      t.getReg .x11=512#64 ∧ t.getReg .x12=dest (i.val) ∧ t.getReg .x1=0x11ac#64 ∧
      RegsPreserved [.x1,.x10,.x11,.x12] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  refine ⟨b1194_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change s.getReg .x13*s.getReg .x22+s.getReg .x9=_
  rw [offset,stride,pool];fin_cases i <;> decide

theorem tail44 (s : MachineState) (pc : s.pc=0x1240#64)
    : let t:=b1240 s
      Steps keygenImage s 6 6 t ∧ t.pc=0x1990#64 ∧ t.getReg .x10=0x160000#64 ∧
      t.getReg .x11=44#64 ∧ t.getReg .x12=dest (5) ∧ t.getReg .x1=0x1258#64 ∧
      RegsPreserved [.x1,.x9,.x10,.x11,.x12] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  refine ⟨b1240_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  rfl

theorem second (s : MachineState) (i : Fin 7) (pc : s.pc=0x1300#64)
    (offset : s.getReg .x13=BitVec.ofNat 64 (512*i.val)) (stride : s.getReg .x22=24#64) (pool : s.getReg .x23=0x22f420#64)
    : let t:=b1300 s
      Steps keygenImage s 6 9 t ∧ t.pc=0x1990#64 ∧ t.getReg .x10=0x160000#64 ∧
      t.getReg .x11=512#64 ∧ t.getReg .x12=dest (6+i.val) ∧ t.getReg .x1=0x1318#64 ∧
      RegsPreserved [.x1,.x10,.x11,.x12] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  refine ⟨b1300_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  change s.getReg .x13*s.getReg .x22+s.getReg .x23=_
  rw [offset,stride,pool];fin_cases i <;> decide

theorem tail296 (s : MachineState) (pc : s.pc=0x13b0#64)
    : let t:=b13b0 s
      Steps keygenImage s 6 6 t ∧ t.pc=0x1990#64 ∧ t.getReg .x10=0x160000#64 ∧
      t.getReg .x11=296#64 ∧ t.getReg .x12=dest (13) ∧ t.getReg .x1=0x13c8#64 ∧
      RegsPreserved [.x1,.x10,.x11,.x12] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  refine ⟨b13b0_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  rfl

theorem deepEdge (s : MachineState) (i : Fin 5) (pc : s.pc=0x11ac#64) (index : s.getReg .x24=BitVec.ofNat 64 i.val)
    (stop : s.getReg .x23=5#64) : let t:=b11ac s
  Steps keygenImage s 2 2 t ∧ t.pc=(if i.val+1=5 then 0x11b4#64 else 0x1114#64) ∧
  t.getReg .x24=.ofNat 64 (i.val+1) ∧ RegsPreserved [.x24] s t ∧ ∀ a,t.getMem a=s.getMem a :=by
  refine ⟨b11ac_steps s pc (by trivial),?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (if s.getReg .x24+1#64 != s.getReg .x23 then 0x1114#64 else 0x11b4#64)=_
    rw [index,stop];fin_cases i <;> decide
  · change s.getReg .x24+1#64=_;rw [index,BitVec.ofNat_add]

theorem shortEdge (s : MachineState) (i : Fin 7) (pc : s.pc=0x1318#64) (index : s.getReg .x24=BitVec.ofNat 64 i.val)
    (stop : s.getReg .x9=7#64) : let t:=b1318 s
  Steps keygenImage s 2 2 t ∧ t.pc=(if i.val+1=7 then 0x1320#64 else 0x127c#64) ∧
  t.getReg .x24=.ofNat 64 (i.val+1) ∧ RegsPreserved [.x24] s t ∧ ∀ a,t.getMem a=s.getMem a :=by
  refine ⟨b1318_steps s pc (by trivial),?_,?_,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩
  · change (if s.getReg .x24+1#64 != s.getReg .x9 then 0x127c#64 else 0x1320#64)=_
    rw [index,stop];fin_cases i <;> decide
  · change s.getReg .x24+1#64=_;rw [index,BitVec.ofNat_add]
#print axioms first
#print axioms tail296
#print axioms deepEdge
end ShrincsGolfCandidate.Caps2833.KG.CohortTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.ClosureBlock
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev stack : Word := 0xdffee0#64

theorem finish (s : MachineState) (p : s.pc=0x15a0#64) (skip : s.getReg .x24=0xffffffffffffffff#64)
    (sp : s.getReg .x2=stack) (link : s.getMem 0xdfffc8#64=0x1038#64) :
  ∃ t,Steps keygenImage s 16 16 t ∧ t.pc=0x1038#64 ∧ t.getReg .x2=0xdfffd0#64 ∧ ∀ x,t.getMem x=s.getMem x := by
  have a:=b15a0_steps s p (by trivial)
  have ip : (b15a0 s).pc=0x1634#64 :=by
    change (if (s.getReg .x24).slt 0 then 0x1634#64 else 0x15a4#64)=_;rw [skip];rfl
  have ss : (b15a0 s).getReg .x2=stack :=sp
  have b:=b1634_steps (b15a0 s) ip (by simp [Result.obligs,Oblig.all,b1634Sym.res,Oblig.holds,Addr.eval,E.eval,ss,stack] <;> decide)
  have ss' : (b1634 (b15a0 s)).getReg .x2=stack :=sp
  have c:=b1664_steps (b1634 (b15a0 s)) rfl (by simp [Result.obligs,Oblig.all,b1664Sym.res,Oblig.holds,Addr.eval,E.eval,ss',stack] <;> decide)
  refine ⟨_,(a.trans b).trans c,?_,?_,fun _=>rfl⟩
  · change s.getMem (s.getReg .x2+232#64) &&& 0xfffffffffffffffe#64=_
    rw [sp,show stack+232#64=0xdfffc8#64 from rfl,link];rfl
  · change s.getReg .x2+240#64=_;rw [sp];rfl
#print axioms finish
end ShrincsGolfCandidate.Caps2833.KG.TreeReturn
end
