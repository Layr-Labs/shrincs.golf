import ShrincsGolfCandidate.Bgs4.Machine.WidthTailFinish
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthBits
set_option maxHeartbeats 800000

private structure DirtyEnd (s t : MachineState) (j : Nat) (bs : List Bool) (v : Nat) : Prop where
  pc : t.pc=boundPc j bs
  cursor : Cursor t j
  cleanIff : t.getReg .x22=0#64 ↔ clean bs v
  ra : t.getReg .x1=s.getReg .x1
  memory : ∀ a,t.getMem a=s.getMem a

private theorem dirtySweep {img : Image} (loaded : CodeAt img 0x2a54 loopCode)
    (bs : List Bool) (v j : Nat) (s : MachineState) (pc : s.pc=0x2a54#64)
    (bound : j+bs.length≤184) (cur : Cursor s (j+bs.length)) (zero : s.getReg .x22=0#64)
    (fit : v<2^bs.length) (data : observes s j bs v) :
    ∃ t n,Steps img s n n t ∧ n≤22*bs.length ∧ DirtyEnd s t j bs v := by
  induction bs generalizing v j with
  | nil =>
    have val : v=0 := by simpa using fit
    exact ⟨s,0,Steps.refl _,by simp,by simpa [boundPc] using pc,by simpa using cur,by simp [zero,clean,val],rfl,fun _ => rfl⟩
  | cons b bs ih =>
    have eq : j+1+bs.length=j+(b::bs).length := by simp;omega
    have half : v/2<2^bs.length := by simp only [List.length_cons,pow_succ] at fit;omega
    obtain ⟨u,n,run,cost,info⟩ := ih (v/2) (j+1) (eq ▸ bound) (eq ▸ cur) half (observes_tail data)
    have pu : u.pc=0x2a54#64 := by simpa [boundPc] using info.pc
    have ji : j<184 := by simp at bound;omega
    obtain ⟨t,took,out⟩ := cell loaded ⟨j,ji⟩ u pu info.cursor.ptr info.cursor.flags info.cursor.index
    obtain ⟨hflag,hbit⟩ := observes_head data
    have dirty := out.dirty
    change t.getReg .x22=u.getReg .x22 ||| ((rawBit j).eval u &&& (narrow j).eval u) at dirty
    have ag : t.getReg .x22=0#64 ↔ clean (b::bs) v := by
      rw [dirty,narrow_mem info.memory,bit_mem info.memory,hflag,hbit,BitVec.or_eq_zero_iff,info.cleanIff]
      have digit : v%2=0 ∨ v%2=1 := by omega
      cases b <;> rcases digit with d|d <;> simp [clean,d,limb,and_comm]
    let cu : Cursor t j := ⟨out.ptr,out.flags,out.index⟩
    have ra := out.ra.trans info.ra
    have mem : ∀ a,t.getMem a=s.getMem a := fun a => (out.memory a).trans (info.memory a)
    by_cases iz : j=0
    · exact ⟨t,n+21,run.trans took,by simp;omega,by simpa [boundPc,nextPcOf,iz] using out.pc,cu,ag,ra,mem⟩
    · have backPc : t.pc=0x2aa8#64 := by simpa [nextPcOf,iz] using out.pc
      have last := rewind loaded t backPc
      exact ⟨t.setPC 0x2a54,n+21+1,(run.trans took).trans last,by simp;omega,
        by simp [boundPc,iz,MachineState.setPC],⟨cu.ptr,cu.flags,cu.index⟩,ag,ra,mem⟩

theorem rejectDirty {img : Image} (loaded : CodeAt img 0x2a30 code)
    (s : MachineState) (entry : s.pc=0x2a30#64) (bs : List Bool) (v : Nat)
    (len : bs.length=184) (fit : v<2^bs.length) (dirty : ¬ clean bs v)
    (flags : ∀ i (hi : i<bs.length), s.getByte (limb (0x2001d+i))≠0 ↔ bs[i]=true)
    (bitmap : ∀ i,i<184 → (s.getByte (limb (3040+i/8))).toNat/2^(i%8)%2=v/2^i%2) :
    ∃ t n m,Steps img s n m t ∧ n≤4200 ∧ m≤4200 ∧
      t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧ t.getReg .x10=1#64 := by
  have data := observed s bs v len flags bitmap
  let u := setup.res.toState s
  have start : Steps img s 9 9 u := symRun_sound setup (CodeAt.sub loaded 0 9 (by decide)) s entry trivial
  have cur : Cursor u (0+bs.length) := by rw [len];exact ⟨rfl,rfl,rfl⟩
  have me : ∀ a,u.getMem a=s.getMem a := SymState.memEq_of_nil rfl s _
  have obs : observes u 0 bs v := by
    intro i hi
    obtain ⟨a,b⟩ := data i hi
    exact ⟨(narrow_mem me _).trans a,(bit_mem me _).trans b⟩
  obtain ⟨u',n,walk,ns,info⟩ := dirtySweep (CodeAt.sub loaded 9 22 (by decide)) bs v 0 u rfl
    (by omega) cur rfl fit obs
  have ne : bs≠[] := by rintro rfl;cases len
  have en : u'.pc=0x2aac#64 := by simpa [boundPc,ne] using info.pc
  obtain ⟨z,m,rk,mc,ranked⟩ := rank_run loaded u' en
  obtain ⟨t,wrote,epc,ended,_⟩ := store_run loaded z ranked.pc (ranked.ptr.trans info.cursor.ptr)
  have failed : z.getReg .x22≠0#64 := by
    intro he
    have w := ranked.err.symm.trans he
    unfold failMask at w
    exact dirty (info.cleanIff.mp (BitVec.or_eq_zero_iff.mp (BitVec.or_eq_zero_iff.mp (BitVec.or_eq_zero_iff.mp w).1).1).1)
  refine ⟨t,_,_,((start.trans walk).trans rk).trans wrote,by omega,by omega,?_,?_⟩
  · rw [epc,ranked.ra,info.ra];rfl
  · exact ended.trans ((status _).trans (if_neg failed))
#print axioms rejectDirty
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
