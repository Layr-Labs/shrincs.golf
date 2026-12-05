import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardAdvance
namespace ShrincsGolfCandidate.Sparse2928.SignGuardCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardPair
set_option maxRecDepth 13000
set_option maxHeartbeats 650000
abbrev W (x:Nat):Word:=BitVec.ofNat 64 x

shrincs_block edgeAddr:=pathRun {} Images.signImage 0x1ce0 1 0x1cdc (pin SymState.init .x2 sp)
def readEdge (s:MachineState):MachineState:=
  (s.setReg .x10 ((s.getWord32 (s.getReg .x10)).signExtend 64)).setPC (s.pc+4)
private theorem readEdgeSteps (s:MachineState) (pc:s.pc=0x1ce0) (valid:accessValid (s.getReg .x10) 4=true):
    Steps Images.signImage s 1 1 (readEdge s):=by
  have f:fetch Images.signImage s=some (.base (.LW .x10 .x10 0)):=by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (Steps.refl _)
  have ok:memoryArgumentsValid s (.LW .x10 .x10 0)=true:=by change accessValid (s.getReg .x10+0) 4=true;simpa using valid
  change (if memoryArgumentsValid s _ then _ else _)=_
  rw [ok]
  change some ((s.setReg .x10 ((s.getWord32 (s.getReg .x10+0)).signExtend 64)).setPC (s.pc+4))=_
  exact congrArg (fun a:Word=>some ((s.setReg .x10 ((s.getWord32 a).signExtend 64)).setPC (s.pc+4))) (BitVec.add_zero _)

shrincs_block byLevel:=symRunAux {} (Images.signCode.drop 825) 0x1ce4 3 SymState.init
shrincs_block smaller:=pathRun {} Images.signImage 0x1cf4 1 0x1cf0 SymState.init
shrincs_block byRow:=symRunAux {} (Images.signCode.drop 829) 0x1cf4 3 (pin SymState.init .x2 sp)
shrincs_block smallerRow:=pathRun {} Images.signImage 0x1d04 1 0x1d00 SymState.init
shrincs_block width:=symRunAux {} (Images.signCode.drop 833) 0x1d04 3 SymState.init

def size (r l:Nat):Nat:=if r=10 then (if l=3 then 11 else 7) else 6
def kept (r:Reg):Bool:= !([Reg.x10,.x11,.x12,.x15,.x16].contains r)
private theorem widen (i:Fin 16):((W i.val).truncate 32).signExtend 64=W i.val:=by revert i;decide +kernel
private theorem equal3 (l:Fin 4):(W l.val==3)=decide (l.val=3):=by revert l;decide +kernel
private theorem equal10 (r:Fin 11):(W r.val==10)=decide (r.val=10):=by revert r;decide +kernel
private theorem count (l:Fin 4):BinOp.eval (.w .sll) 2 (W l.val)=W (2*2^l.val):=by revert l;decide +kernel
private theorem nonneg (l:Fin 4):(!BitVec.slt 0 (W (2*2^l.val)))=false:=by revert l;decide +kernel
structure Opened (s t:MachineState) (row:Fin 11) (l:Fin 4) (edge:Fin 16):Prop where
  pc:t.pc=0x1d10
  path:t.getReg .x10=W edge.val
  cap:t.getReg .x15=W (size row.val l.val)
  count:t.getReg .x16=W (2*2^l.val)
  regs (r:Reg):kept r=true→t.getReg r=s.getReg r
  mem:t.mem=s.mem

private theorem levelBranch (s:MachineState) (l:Fin 4) (pc:s.pc=0x1ce4) (lev:s.getReg .x14=W l.val):
    ∃ u k,Steps Images.signImage s k k u ∧ k≤4 ∧ u.pc=0x1cf4 ∧
      u.getReg .x15=W (if l.val=3 then 11 else 7) ∧
      (∀ r:Reg,r ≠ .x11 → r ≠ .x15 → u.getReg r=s.getReg r) ∧ u.mem=s.mem:=by
  let t:=byLevel.res.toState s
  have tr:=block_steps byLevel (codeAt_drop Images.signImage 0x1ce4 825 rfl (by decide)) trivial (init_entry s pc)
  have where':t.pc=(if l.val=3 then (0x1cf4:Word) else 0x1cf0):=by
    change (if s.getReg .x14==3 then (0x1cf4:Word) else 0x1cf0)=_
    rw [lev,equal3];simp
  by_cases lt:l.val=3
  · refine ⟨t,3,tr,by decide,by simpa only [if_pos lt] using where',?_,?_,rfl⟩
    · rw [if_pos lt];rfl
    · intro r a b;cases r <;> first | rfl | contradiction
  · have go:=path_steps smaller (s:=t) trivial (init_entry t (by simpa only [if_neg lt] using where'))
    refine ⟨_,4,tr.trans go,by decide,rfl,?_,?_,rfl⟩
    · rw [if_neg lt];rfl
    · intro r a b;cases r <;> first | rfl | contradiction

private theorem rowBranch (s:MachineState) (r:Fin 11) (l:Fin 4) (pc:s.pc=0x1cf4) (stk:s.getReg .x2=sp)
    (row:s.getMem 0xffaae0=W r.val) (prev:s.getReg .x15=W (if l.val=3 then 11 else 7)):
    ∃ u k,Steps Images.signImage s k k u ∧ k≤4 ∧ u.pc=0x1d04 ∧ u.getReg .x15=W (size r.val l.val) ∧
      (∀ z:Reg,z ≠ .x11 → z ≠ .x12 → z ≠ .x15 → u.getReg z=s.getReg z) ∧ u.mem=s.mem:=by
  let t:=byRow.res.toState s
  have tr:=block_steps byRow (codeAt_drop Images.signImage 0x1cf4 829 rfl (by decide)) trivial (pin_entry (init_entry s pc) stk)
  have where':t.pc=(if r.val=10 then (0x1d04:Word) else 0x1d00):=by
    change (if s.getMem 0xffaae0==10 then (0x1d04:Word) else 0x1d00)=_
    rw [row,equal10];simp
  by_cases eq:r.val=10
  · refine ⟨t,3,tr,by decide,by simpa only [if_pos eq] using where',?_,?_,rfl⟩
    · rw [size,if_pos eq];exact prev
    · intro z a b c;cases z <;> first | contradiction | exact stk.symm | rfl
  · have go:=path_steps smallerRow (s:=t) trivial (init_entry t (by simpa only [if_neg eq] using where'))
    refine ⟨_,4,tr.trans go,by decide,rfl,?_,?_,rfl⟩
    · rw [size,if_neg eq];rfl
    · intro z a b c;cases z <;> first | contradiction | exact stk.symm | rfl

theorem run (s:MachineState) (r:Fin 11) (l:Fin 4) (edge:Fin 16) (p:Word) (pc:s.pc=0x1cdc) (stack:s.getReg .x2=sp)
    (lev:s.getReg .x14=W l.val) (row:s.getMem 0xffaae0=W r.val) (loc:s.getMem 0xffaad8=p)
    (safe:accessValid p 4=true) (data:s.getWord32 p=(W edge.val).truncate 32):
    ∃ t k,Steps Images.signImage s k k t ∧ k≤13 ∧ Opened s t r l edge:=by
  let u:=edgeAddr.res.toState s
  have a:=path_steps edgeAddr (s:=s) trivial (pin_entry (init_entry s pc) stack)
  have adr:u.getReg .x10=p:=loc
  have b:=readEdgeSteps u rfl (adr▸safe)
  let v:=readEdge u
  have x:v.getReg .x10=W edge.val:=by change (s.getWord32 (u.getReg .x10)).signExtend 64=_;rw [adr,data,widen]
  obtain ⟨w,kw,c,cost,wp,cw,regw,mw⟩:=levelBranch v l rfl lev
  obtain ⟨y,ky,d,db,yp,cy,regy,my⟩:=rowBranch w r l wp ((regw _ (by decide) (by decide)).trans rfl) ((congrFun mw _).trans row) cw
  have z:=block_steps width (codeAt_drop Images.signImage 0x1d04 833 rfl (by decide)) trivial (init_entry y yp)
  let t:=width.res.toState y
  have level:y.getReg .x14=W l.val:=(regy _ (by decide) (by decide) (by decide)).trans ((regw _ (by decide) (by decide)).trans lev)
  have width':t.getReg .x16=W (2*2^l.val):=by change BinOp.eval (.w .sll) 2 (y.getReg .x14)=_;rw [level,count]
  have fin:t.pc=0x1d10:=by
    change (if !BitVec.slt 0 (BinOp.eval (.w .sll) 2 (y.getReg .x14)) then (0x1e34:Word) else 0x1d10)=_
    rw [level,count,nonneg];rfl
  refine ⟨t,_,(((a.trans b).trans c).trans d).trans z,by change 1+1+kw+ky+3≤13;omega,fin,
    (regy _ (by decide) (by decide) (by decide)).trans ((regw _ (by decide) (by decide)).trans x),cy,width',?_,my.trans mw⟩
  intro rr hr
  have yy:t.getReg rr=y.getReg rr:=by cases rr <;> first | cases (show false=true from hr) | rfl
  apply yy.trans ((regy _ ?_ ?_ ?_).trans ((regw _ ?_ ?_).trans ?_))
  all_goals cases rr <;> first | contradiction | cases (show false=true from hr) | exact stack.symm | rfl | decide
end ShrincsGolfCandidate.Sparse2928.SignGuardCap
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardCap.run
