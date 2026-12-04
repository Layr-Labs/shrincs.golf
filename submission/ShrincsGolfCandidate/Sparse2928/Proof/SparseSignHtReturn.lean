import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLevels
namespace ShrincsGolfCandidate.Sparse2928.SignHtReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
def tracked:List Reg:=[.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def spills:List Word:=[0xffded8,0xffded0,0xffdec8,0xffdec0,0xffdeb8,0xffdeb0,0xffdea8,0xffdea0,0xffde98,0xffde90,0xffde88,0xffde80,0xffde78]
def Saved (s base:MachineState):Prop:=∀ i:Fin 13,s.getMem (spills.getD i.val 0)=base.getReg (tracked.getD i.val .x0)
def outside (a:Word) := a.toNat<0xffe0d8 ∨ 0xffe0f0≤a.toNat
shrincs_block restore:=pathRun {} Images.signImage 0x20c4 25 0x271c (pin (pin SymState.init .x2 sp) .x22 0xffe0d8)
shrincs_block ret:=pathRun {} Images.signImage 0x2a20 1 0x20c4 (pin SymState.init .x1 0x2a20)

structure Output (s t base:MachineState) (root:Node):Prop where
  pc:t.pc=0x2a20
  sp:t.getReg .x2=0xffdee0
  keep(i:Fin 13):t.getReg (tracked.getD i.val .x0)=base.getReg (tracked.getD i.val .x0)
  global(r:Reg):r∈[Reg.x3,.x4]→t.getReg r=s.getReg r
  lo:t.getMem 0xffe0d8=root.1
  hi:t.getMem 0xffe0e0=root.2
  top:t.getMem 0xffe0e8=0
  frame(a:Word):outside a→t.getMem a=s.getMem a

theorem run (s base:MachineState) (root:Node) (pc:s.pc=0x271c) (stk:s.getReg .x2=sp) (dest:s.getReg .x22=0xffe0d8)
    (ra:base.getReg .x1=0x2a20) (saved:Saved s base) (words:∀ k:Fin 3,s.getMem (SignHtPairHash.lane 0 k.val)=SignHtPairHash.which root k):
    ∃ t,Steps Images.signImage s 25 25 t ∧ Output s t base root:=by
  let u:=restore.res.toState s
  have first:=path_steps restore (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) stk) dest)
  have ur:u.getReg .x1=0x2a20:=(saved 0).trans ra
  have last:=path_steps ret (s:=u) trivial (pin_entry (init_entry u (by rfl)) ur)
  refine ⟨_,first.trans last,rfl,rfl,?_,?_,words 0,words 1,words 2,?_⟩
  · intro i;fin_cases i
    · exact ra.symm
    · exact saved 1
    · exact saved 2
    · exact saved 3
    · exact saved 4
    · exact saved 5
    · exact saved 6
    · exact saved 7
    · exact saved 8
    · exact saved 9
    · exact saved 10
    · exact saved 11
    · exact saved 12
  · intro r hr;rcases (List.mem_cons.mp hr) with e|b
    · subst r;rfl
    · rcases (List.mem_cons.mp b) with e|n
      · subst r;rfl
      · cases n
  · intro a bounds;exact result_frame_outside_constants restore.res s 0xffe0d8 0xffe0f0 a bounds (by decide +kernel)
end ShrincsGolfCandidate.Sparse2928.SignHtReturn
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtReturn.run
