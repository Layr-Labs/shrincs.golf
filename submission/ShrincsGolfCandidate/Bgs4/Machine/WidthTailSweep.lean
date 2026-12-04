import ShrincsGolfCandidate.Bgs4.Machine.WidthTailArithmetic
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthBits
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def boundPc (j : Nat) (bs : List Bool) : Word :=
  if j=0 ∧ bs≠[] then 0x2aac else 0x2a54

structure Cursor (s : MachineState) (j : Nat) : Prop where
  ptr : s.getReg .x8=3040
  flags : s.getReg .x9=0x2001d
  index : s.getReg .x18=limb j

structure EndOf (s t : MachineState) (j : Nat) (bs : List Bool) (v : Nat) : Prop where
  pc : t.pc=boundPc j bs
  cursor : Cursor t j
  acc : Acc t (gather bs v) (lanes bs)
  ra : t.getReg .x1=s.getReg .x1
  memory : ∀ a,t.getMem a=s.getMem a

theorem sweep {img : Image} (loaded : CodeAt img 0x2a54 loopCode)
    (bs : List Bool) (v j : Nat) (s : MachineState) (pc : s.pc=0x2a54#64)
    (bound : j+bs.length≤184) (cur : Cursor s (j+bs.length)) (zero : Acc s 0 0)
    (good : clean bs v) (data : observes s j bs v) :
    ∃ t n, Steps img s n n t ∧ n≤22*bs.length ∧ EndOf s t j bs v := by
  induction bs generalizing v j with
  | nil =>
    refine ⟨s,0,Steps.refl _,by simp,?_,?_,zero,rfl,fun _ => rfl⟩
    · simpa [boundPc] using pc
    · simpa using cur
  | cons b bs ih =>
    have eq : j+1+bs.length=j+(b::bs).length := by simp;omega
    have tailGood : clean bs (v/2) := by cases b <;> first | exact good | exact good.2
    obtain ⟨u,n,run,cost,info⟩ := ih (v/2) (j+1) (eq ▸ bound) (eq ▸ cur) tailGood (observes_tail data)
    have pu : u.pc=0x2a54#64 := by simpa [boundPc] using info.pc
    have ji : j<184 := by simp at bound;omega
    obtain ⟨t,took,cellOut⟩ := cell loaded ⟨j,ji⟩ u pu info.cursor.ptr info.cursor.flags info.cursor.index
    have hd := observes_head data
    have ac := advance info.acc cellOut good ((narrow_mem info.memory j).trans hd.1)
      ((bit_mem info.memory j).trans hd.2)
    let cu : Cursor t j := ⟨cellOut.ptr,cellOut.flags,cellOut.index⟩
    have ra := cellOut.ra.trans info.ra
    have mem : ∀ a,t.getMem a=s.getMem a := fun a => (cellOut.memory a).trans (info.memory a)
    by_cases iz : j=0
    · exact ⟨t,n+21,run.trans took,by simp;omega,
        by simpa [boundPc,nextPcOf,iz] using cellOut.pc, cu,ac,ra,mem⟩
    · have backPc : t.pc=0x2aa8#64 := by simpa [nextPcOf,iz] using cellOut.pc
      have last := rewind loaded t backPc
      refine ⟨t.setPC 0x2a54,n+21+1,(run.trans took).trans last,by simp;omega,?_,?_,?_,ra,mem⟩
      · simp [boundPc,iz,MachineState.setPC]
      · exact ⟨cu.ptr,cu.flags,cu.index⟩
      · exact ⟨ac.low,ac.high,ac.count,ac.dirty⟩

theorem gather_run {img : Image} (loaded : CodeAt img 0x2a30 code) (s : MachineState)
    (entry : s.pc=0x2a30#64) (bs : List Bool) (v : Nat) (size : bs.length=184)
    (good : clean bs v) (data : observes s 0 bs v) :
    ∃ t n,Steps img s n n t ∧ n≤4057 ∧ t.pc=0x2aac#64 ∧
      t.getReg .x8=3040 ∧ Acc t (gather bs v) (lanes bs) ∧ t.getReg .x1=s.getReg .x1 ∧
      ∀ a,t.getMem a=s.getMem a := by
  have initAt : CodeAt img 0x2a30 setupCode := CodeAt.sub loaded 0 9 (by decide)
  have loopAt : CodeAt img 0x2a54 loopCode := CodeAt.sub loaded 9 22 (by decide)
  let u := setup.res.toState s
  have start : Steps img s 9 9 u := symRun_sound setup initAt s entry trivial
  have now : u.pc=0x2a54#64 := rfl
  have cur : Cursor u (0+bs.length) := by rw [size]; exact ⟨rfl,rfl,rfl⟩
  have zm : Acc u 0 0 := ⟨rfl,rfl,rfl,rfl⟩
  have memU : ∀ a,u.getMem a=s.getMem a := SymState.memEq_of_nil rfl s _
  have obs : observes u 0 bs v := by
    intro i hi
    obtain ⟨f,b⟩ := data i hi
    exact ⟨(narrow_mem memU _).trans f,(bit_mem memU _).trans b⟩
  obtain ⟨t,n,run,cost,info⟩ := sweep loopAt bs v 0 u now (by omega) cur zm good obs
  have ne : bs≠[] := by intro h;rw [h] at size;cases size
  exact ⟨t,9+n,start.trans run,by omega,by simpa [boundPc,ne] using info.pc,
    info.cursor.ptr,info.acc,info.ra,fun a => (info.memory a).trans (memU a)⟩

#print axioms gather_run
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
