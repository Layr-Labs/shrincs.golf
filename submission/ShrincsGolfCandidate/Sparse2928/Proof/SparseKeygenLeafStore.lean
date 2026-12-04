import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenStore
namespace ShrincsGolfCandidate.Sparse2928.KeygenLeafStore
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenChain
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

def start := pin (pin SymState.init .x2 sp) .x24 (BitVec.ofNat 64 src)
shrincs_block calcAddr := pathRun {} Images.keygenImage 0x1258 7 0x123c start
shrincs_block save := pathRun {} Images.keygenImage 0x1268 4 0x1258 SymState.init
shrincs_block loadBound := pathRun {} Images.keygenImage 0x126c 1 0x1268 (pin SymState.init .x2 sp)
shrincs_block branch := symRunAux {} (Images.keygenCode.drop 155) 0x126c 1 SymState.init
def slot (n : Nat) : Word := BitVec.ofNat 64 (0xff9ce8+24*n)
def next (n : Nat) : Word := if n=256 then 0x1510 else 0x1270
def held (r : Reg) := r∈[Reg.x2,.x8,.x9,.x19,.x22,.x23,.x24,.x25,.x27]
structure Output (s t : MachineState) (i : Fin 256) (root : Node) : Prop where
  pc : t.pc=next (i.val+1)
  leaf : t.getReg .x18=BitVec.ofNat 64 (i.val+1)
  lo : t.getMem (slot i.val)=root.1
  hi : t.getMem (slot i.val+8)=root.2
  top : t.getMem (slot i.val+16)=0
  regs (r) : held r→t.getReg r=s.getReg r
  mem (a : Word) : a≠slot i.val → a≠slot i.val+8 → a≠slot i.val+16 → t.getMem a=s.getMem a

private def atReg (k : Word) : Addr := ⟨some (.reg .x13),k⟩

private theorem value (s : MachineState) : (loadBound.res.toState s).getReg .x10=s.getMem 0xff9a20 := rfl
private theorem branch_pc (s : MachineState) : (branch.res.toState s).pc=
    (if s.getReg .x18==s.getReg .x10 then (0x1510 : Word) else 0x1270) := rfl
private theorem mem (s : MachineState) (a : Word) : (branch.res.toState (loadBound.res.toState s)).getMem a=s.getMem a := rfl
private theorem frame (s : MachineState) (a : Word) (h0 : a≠(atReg 0).eval s) (h1 : a≠(atReg 8).eval s) (h2 : a≠(atReg 16).eval s) :
    (save.res.toState s).getMem a=s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [save.res,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact h2
  · exact h1
  · exact h0
private theorem absent (i : Fin 256) (j : Fin 3) : (0xff9a20 : Word)≠slot i.val+BitVec.ofNat 64 (8*j.val) := by
  revert i j;decide +kernel

private theorem addrOf (i : Fin 256) :
    ((BitVec.ofNat 64 i.val <<< 5)-(BitVec.ofNat 64 i.val <<< 3))+0xff9ce8=slot i.val := by
  revert i;decide +kernel
private theorem allowed (i : Fin 256) :
    accessValid (slot i.val+16) 8=true ∧ accessValid (slot i.val+8) 8=true ∧ accessValid (slot i.val+0) 8=true := by
  revert i;decide +kernel
private theorem inc (i : Fin 256) : BitVec.ofNat 64 i.val+1=BitVec.ofNat 64 (i.val+1) := by
  revert i;decide +kernel
private theorem whereNext (i : Fin 256) : (if BitVec.ofNat 64 (i.val+1)==256 then (0x1510 : Word) else 0x1270)=next (i.val+1) := by
  revert i;decide +kernel

structure Ready (s u : MachineState) (i : Fin 256) (root : Node) : Prop where
  pc : u.pc=0x1258
  addr : u.getReg .x13=slot i.val
  low : u.getReg .x10=root.1
  high : u.getReg .x11=root.2
  index : u.getReg .x18=BitVec.ofNat 64 i.val
  regs (r) : held r→u.getReg r=s.getReg r
  mem (a : Word) : u.getMem a=s.getMem a

private theorem setup (s : MachineState) (i : Fin 256) (root : Node) (pc : s.pc=0x123c) (stk : s.getReg .x2=sp)
    (srcR : s.getReg .x24=BitVec.ofNat 64 src) (idx : s.getReg .x18=BitVec.ofNat 64 i.val)
    (lo : s.getMem 0xfffea8=root.1) (hi : s.getMem 0xfffeb0=root.2) :
    ∃ u,Steps Images.keygenImage s 7 7 u ∧ Ready s u i root := by
  refine ⟨_,path_steps calcAddr (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) stk) srcR),rfl,?_,lo,hi,idx,?_,fun _=>rfl⟩
  · change ((s.getReg .x18 <<< 5)-(s.getReg .x18 <<< 3))+(0xff9ce8 : Word)=_
    rw [idx];exact addrOf i
  · intro r hr;cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact stk.symm | exact srcR.symm | rfl

structure Written (s t : MachineState) (i : Fin 256) (root : Node) : Prop where
  pc : t.pc=0x1268
  nextIndex : t.getReg .x18=BitVec.ofNat 64 (i.val+1)
  count : t.getMem 0xff9a20=256
  lo : t.getMem (slot i.val)=root.1
  hi : t.getMem (slot i.val+8)=root.2
  top : t.getMem (slot i.val+16)=0
  regs (r) : held r→t.getReg r=s.getReg r
  mem (a : Word) : a≠slot i.val → a≠slot i.val+8 → a≠slot i.val+16 → t.getMem a=s.getMem a

private theorem write (s u : MachineState) (i : Fin 256) (root : Node) (h : Ready s u i root) (n : s.getMem 0xff9a20=256) :
    ∃ t,Steps Images.keygenImage u 4 4 t ∧ Written s t i root := by
  have valid : save.res.obligs u := by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.addr]
    exact allowed i
  have p0 : (atReg 0).eval u=slot i.val := (congrArg (fun x : Word=>x+0) h.addr).trans (BitVec.add_zero _)
  have at' (k : Word) : (atReg k).eval u=slot i.val+k := congrArg (fun x : Word=>x+k) h.addr
  refine ⟨_,path_steps save valid (init_entry u h.pc),rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change u.getReg .x18+1=_;rw [h.index];exact inc i
  · exact (frame u _ ((at' 0)▸absent i 0) ((at' 8)▸absent i 1) ((at' 16)▸absent i 2)).trans ((h.mem _).trans n)
  · rw [←p0];exact (Result.toState_getMem_of_read save.res u (cfg:={}) (k:=atReg 0) rfl trivial).trans h.low
  · rw [←at' 8];exact (Result.toState_getMem_of_read save.res u (cfg:={}) (k:=atReg 8) rfl trivial).trans h.high
  · rw [←at' 16];exact Result.toState_getMem_of_read save.res u (cfg:={}) (k:=atReg 16) rfl trivial
  · intro r hr;apply Eq.trans _ (h.regs r hr);cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | rfl
  · intro a h0 h1 h2;exact (frame u a (p0▸h0) ((at' 8)▸h1) ((at' 16)▸h2)).trans (h.mem a)

private theorem finish (s t : MachineState) (i : Fin 256) (root : Node) (h : Written s t i root) (stk : s.getReg .x2=sp) :
    ∃ z,Steps Images.keygenImage t 2 2 z ∧ Output s z i root := by
  let v:=loadBound.res.toState t
  have sp':=(h.regs .x2 (by unfold held;decide)).trans stk
  have ld:=path_steps loadBound (s:=t) trivial (pin_entry (init_entry t h.pc) sp')
  have rest:=block_steps branch (codeAt_drop Images.keygenImage 0x126c 155 rfl (by decide)) trivial (init_entry v (show v.pc=0x126c by rfl))
  refine ⟨_,ld.trans rest,?_,h.nextIndex,h.lo,h.hi,h.top,?_,h.mem⟩
  · rw [branch_pc v,(value t).trans h.count,show v.getReg .x18=BitVec.ofNat 64 (i.val+1) from h.nextIndex];exact whereNext i
  · intro r hr;apply Eq.trans _ (h.regs r hr);cases r <;> first | exact False.elim (absurd hr (by unfold held;decide)) | exact sp'.symm | rfl

theorem run (s : MachineState) (i : Fin 256) (root : Node) (pc : s.pc=0x123c) (stk : s.getReg .x2=sp)
    (srcR : s.getReg .x24=BitVec.ofNat 64 src) (idx : s.getReg .x18=BitVec.ofNat 64 i.val)
    (n : s.getMem 0xff9a20=256) (lo : s.getMem 0xfffea8=root.1) (hi : s.getMem 0xfffeb0=root.2) :
    ∃ t, Steps Images.keygenImage s 13 13 t ∧ Output s t i root := by
  obtain ⟨t,a,ready⟩:=setup s i root pc stk srcR idx lo hi
  obtain ⟨u,b,written⟩:=write s t i root ready n
  obtain ⟨z,c,out⟩:=finish s u i root written stk
  exact ⟨z,(a.trans b).trans c,out⟩
end ShrincsGolfCandidate.Sparse2928.KeygenLeafStore
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenLeafStore.run
