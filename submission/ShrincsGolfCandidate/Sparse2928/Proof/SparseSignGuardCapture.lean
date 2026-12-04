import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardHash
namespace ShrincsGolfCandidate.Sparse2928.SignGuardClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

def lane (i : Fin 180) (q : Fin 3) : Word := BitVec.ofNat 64 (0xffe178+24*i.val+8*q.val)
def which (x : Node129) (q : Fin 3) : Word := if q.val=0 then x.1 else if q.val=1 then x.2.1 else topBit64 x.2.2
def Stored (s : MachineState) (slot : Fin 180) (x : Node129) := ∀ q,s.getMem (lane slot q)=which x q

def slotAddr (k : Word) : Addr := ⟨some (.reg .x28),k⟩
shrincs_block ifSave := symRunAux {} (Images.signCode.drop 883) 0x1dcc 1 SymState.init
shrincs_block store := pathRun {} Images.signImage 0x1ddc 3 0x1dd0 SymState.init
shrincs_block ifLast := symRunAux {} (Images.signCode.drop 887) 0x1ddc 1 SymState.init
theorem lane_addr (slot : Fin 180) (q : Fin 3) :
    lane slot 0+BitVec.ofNat 64 (8*q.val)=lane slot q := by revert slot q;decide +kernel
theorem lane_safe (slot : Fin 180) : accessValid (lane slot 0+16) 8=true ∧
    accessValid (lane slot 0+8) 8=true ∧ accessValid (lane slot 0+0) 8=true := by revert slot;decide +kernel
theorem lane_out (slot : Fin 180) (q : Fin 3) : outside (lane slot q) := by unfold outside;revert slot q;decide +kernel
theorem lane_nonzero (slot : Fin 180) : lane slot 0≠0 := by revert slot;decide +kernel

private theorem copied (s : MachineState) (q : Fin 3) :
    (store.res.toState s).getMem ((slotAddr (BitVec.ofNat 64 (8*q.val))).eval s)=
    (if q.val=0 then s.getReg .x10 else if q.val=1 then s.getReg .x11 else s.getReg .x12) := by
  fin_cases q
  · exact Result.toState_getMem_of_read store.res s (cfg:={}) (k:=slotAddr 0) rfl trivial
  · exact Result.toState_getMem_of_read store.res s (cfg:={}) (k:=slotAddr 8) rfl trivial
  · exact Result.toState_getMem_of_read store.res s (cfg:={}) (k:=slotAddr 16) rfl trivial

structure Written (s t : MachineState) (slot : Fin 180) (x : Node129) : Prop where
  values : Stored t slot x
  mem (a : Word) : (∀ q,a≠lane slot q) → t.getMem a=s.getMem a

theorem capture (s : MachineState) (slot : Fin 180) (x : Node129) (pc:s.pc=0x1dcc)
    (dstReg:s.getReg .x28=lane slot 0) (count:s.getReg .x30=0)
    (lo:s.getReg .x10=x.1) (hi:s.getReg .x11=x.2.1) (top:s.getReg .x12=topBit64 x.2.2) :
    ∃ t, Steps Images.signImage s 4 4 t ∧ t.pc=0x1ddc ∧
      (∀ r,t.getReg r=s.getReg r) ∧ Written s t slot x := by
  let u:=ifSave.res.toState s
  have test:=block_steps ifSave (codeAt_drop Images.signImage 0x1dcc 883 rfl (by decide)) trivial (init_entry s pc)
  have p:u.pc=0x1dd0:=by change (if !(s.getReg .x30==0) then _ else _)=_;rw [count];rfl
  have dr:u.getReg .x28=lane slot 0:=dstReg
  have valid : store.res.obligs u:=by
    simp only [Result.obligs,store.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dr];exact lane_safe slot
  let t:=store.res.toState u
  have wr:=path_steps store valid (init_entry u p)
  have adr (q : Fin 3) : (slotAddr (BitVec.ofNat 64 (8*q.val))).eval u=lane slot q :=
    (congrArg (fun a:Word=>a+BitVec.ofNat 64 (8*q.val)) dr).trans (lane_addr slot q)
  refine ⟨t,test.trans wr,rfl,fun r=>by cases r <;> rfl,⟨?_,?_⟩⟩
  · intro q
    have qv := copied u q
    rw [adr] at qv
    exact qv.trans (by fin_cases q;exact lo;exact hi;exact top)
  · intro a outside'
    apply Result.toState_getMem_frame store.res u a
    intro z hz
    change z∈[_ , _, _] at hz
    rcases List.mem_cons.mp hz with eq|more
    · subst z;exact (adr 2)▸outside' 2
    · rcases List.mem_cons.mp more with eq|more
      · subst z;exact (adr 1)▸outside' 1
      · obtain rfl:=List.mem_singleton.mp more;exact (adr 0)▸outside' 0

theorem skipCapture (s:MachineState) (pc:s.pc=0x1dcc) (nz:s.getReg .x30≠0) :
    let t:=ifSave.res.toState s
    Steps Images.signImage s 1 1 t ∧ t.pc=0x1ddc ∧ (∀ r,t.getReg r=s.getReg r) ∧ (∀ a,t.getMem a=s.getMem a) := by
  refine ⟨block_steps ifSave (codeAt_drop Images.signImage 0x1dcc 883 rfl (by decide)) trivial (init_entry s pc),?_,fun r=>by cases r <;> rfl,fun _=>rfl⟩
  change (if !(s.getReg .x30==0) then (0x1ddc:Word) else 0x1dd0)=_
  rw [beq_eq_false_iff_ne.mpr nz];rfl

theorem lastGate (s:MachineState) (pc:s.pc=0x1ddc) :
    let t:=ifLast.res.toState s
    Steps Images.signImage s 1 1 t ∧ t.pc=(if s.getReg .x26==0 then 0x1d58 else 0x1de0) ∧
      (∀ r,t.getReg r=s.getReg r) ∧ (∀ a,t.getMem a=s.getMem a) :=
  ⟨block_steps ifLast (codeAt_drop Images.signImage 0x1ddc 887 rfl (by decide)) trivial (init_entry s pc),rfl,fun r=>by cases r <;> rfl,fun _=>rfl⟩

end ShrincsGolfCandidate.Sparse2928.SignGuardClimb
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardClimb.capture
