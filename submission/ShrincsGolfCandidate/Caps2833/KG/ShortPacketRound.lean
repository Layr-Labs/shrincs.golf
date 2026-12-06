import ShrincsGolfCandidate.Caps2833.KG.PacketCopy
import ShrincsGolfCandidate.Caps2833.Signer.Ordered
import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode
import ShrincsGolfCandidate.Caps2833.KG.Tail296PacketCode
import ShrincsGolfCandidate.Caps2833.PacketModel

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.ShortPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
open PacketFrame (cellWord dataWord cell_nat cell_disjoint write_ne write_at)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
structure Ready (s : MachineState) (sk : SecretKey) (origin i : Nat) : Prop where
  pc : s.pc = if i=258 then 0x1300#64 else 0x12b8#64
  input : PacketQuery.Input s sk 3 0 (origin+i)
  tape : s.getReg .x14=cell i
  stop : s.getReg .x8=cell 258
  bump : s.getReg .x27=4096#64

def Outside (i : Nat) (x : Word) : Prop :=
  x≠src ∧ (∀ k : Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val)) ∧ ∀ k : Fin 4,x≠cellWord i k

abbrev clob : List Reg := [.x5,.x10,.x11,.x12,.x14]

theorem registers (s : MachineState) (a : BitVec 256) : RegsPreserved clob s (endState s a) := by
  intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl

theorem away (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<258) (a : BitVec 256)
    (ready : Ready s sk origin i) (x : Word) (ho : Outside i x) : (endState s a).getMem x=s.getMem x := by
  obtain ⟨header,scratch,tape⟩:=ho
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne header,write_ne _ _ _ _ tape]
  let u:=b12b8 s
  have ds : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [ready.input.ptr];rfl
  change (writeHash u a).getMem x=s.getMem x
  exact writeHash_getMem_ne u a x (ds ▸ scratch 0) (ds ▸ scratch 1) (ds ▸ scratch 2) (ds ▸ scratch 3)

theorem write (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<258) (a : BitVec 256)
    (ready : Ready s sk origin i) (k : Fin 4) : (endState s a).getMem (cellWord i k)=dataWord a k := by
  have h : cellWord i k ≠ src := by
    intro e;have j:=congrArg BitVec.toNat e;rw [cell_nat _ (by omega) _] at j;change _=0xdfff28 at j;have:=k.isLt;omega
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne h,write_at _ _ _ (by omega)]

private theorem bump_tag (i : Nat) :
    BitVec.ofNat 64 (45+256*3+4096*i)+4096#64=BitVec.ofNat 64 (45+256*3+4096*(i+1)) :=by
  change BitVec.ofNat 64 (45+256*3+4096*i)+BitVec.ofNat 64 4096=_
  rw [←BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem nextReady (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<258) (a : BitVec 256)
    (ready : Ready s sk origin i) : Ready (endState s a) sk origin (i+1) := by
  have ctl:=control (b12b8 s) a i hi ready.tape ready.stop
  have hd : (endState s a).getMem src=BitVec.ofNat 64 (45+256*3+4096*(origin+(i+1))) := by
    have tag : s.getMem src=BitVec.ofNat 64 (45+256*3+4096*(origin+i)) :=ready.input.addr
    rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_eq,tag,ready.bump]
    exact bump_tag (origin+i)
  have rest (j : Fin 7) : (endState s a).getMem (src+BitVec.ofNat 64 (8*(j.val+1)))=s.getMem (src+BitVec.ofNat 64 (8*(j.val+1))) := by
    apply away _ _ _ _ hi _ ready
    have ext : (src+BitVec.ofNat 64 (8*(j.val+1))).toNat=0xdfff28+8*(j.val+1) := by have:=j.isLt;simp [src,BitVec.toNat_add];omega
    refine ⟨?_,?_,?_⟩
    · intro e;have t:=congrArg BitVec.toNat e;rw [ext] at t;change _=0xdfff28 at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext] at t;have:=k.isLt;simp [dst,BitVec.toNat_add] at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext,cell_nat _ (by omega) _] at t;have:=k.isLt;omega
  exact ⟨ctl.2,⟨ready.input.ptr,hd,(rest 0).trans ready.input.treeId,(rest 1).trans ready.input.key0,
    (rest 2).trans ready.input.key1,(rest 3).trans ready.input.z0,(rest 4).trans ready.input.z1,
    (rest 5).trans ready.input.z2,(rest 6).trans ready.input.z3⟩,ctl.1,ready.stop,ready.bump⟩

theorem run (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<258) (r : Ready s sk origin i) :
    SimRun keygenImage s (Signer.ask (Logical.privateQuery sk 45 3 0 (origin+i))) 18
      (fun t a c=>t=endState s a ∧ c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have pc:=r.pc;rw [if_neg (by omega)] at pc
  have h:=PacketQuery.short512 s pc sk 3 0 (origin+i) r.input
  apply h.then_steps_var (M:=13)
  rintro t a c ⟨rfl,_,_,_,_,_,_,_,rfl⟩ _
  have ordinary:=steps (b12b8 s) a i hi rfl r.input.ptr r.tape
  exact ⟨13,13,_,by decide,ordinary,rfl,rfl⟩


#print axioms run
#print axioms nextReady
end ShrincsGolfCandidate.Caps2833.KG.ShortPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.HeaderShort
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open HeaderCode
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState) (sk:SecretKey) (pc:s.pc=0x127c#64) (sp:s.getReg .x2=PacketQuery.sp)
    (tree:s.getReg .x18=0#64) (lo:s.getMem 0#64=sk.extractLsb' 0 64) (hi:s.getMem 8#64=sk.extractLsb' 64 64)
    (i : Fin 7) (counter:s.getReg .x24=.ofNat 64 i.val) (factor:s.getReg .x25=0x102000#64) (base:s.getReg .x21=813#64) (first:s.getReg .x26=0x522000#64) (stop:s.getReg .x8=PacketCopy.cell 258) (inc:s.getReg .x27=4096#64) :
    let t:=b12ac (b127c s)
    Steps keygenImage s 15 18 t ∧ ShortPacket.Ready t sk (1314+258*i.val) 0 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
    (∀ x:Word,(x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64 ∨ x=0xdffef8#64)→t.getMem x=s.getMem x) ∧ t.getReg .x13=.ofNat 64 (512*i.val) :=by
  let u:=b127c s
  let t:=b12ac u
  have spU:u.getReg .x2=PacketQuery.sp:=sp
  have U:Steps keygenImage s _ _ u:=b127c_steps s pc (by simp [Result.obligs,b127cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,PacketQuery.sp] <;> decide)
  have T:Steps keygenImage u _ _ t:=b12ac_steps u rfl (by simp [Result.obligs,b12acSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,PacketQuery.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64 ∨ x=0xdffef8#64) : t.getMem x=s.getMem x:=by
    have once (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b127c v).getMem x=v.getMem x:=by
      change memEval v b127cSym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b127cSym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    have twice (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b12ac v).getMem x=v.getMem x:=by
      change memEval v b12acSym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b12acSym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    exact (twice u spU).trans (once s sp)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b12acSym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b127cSym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,⟨rfl,⟨sp,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,R,frame,?_⟩
  all_goals simp (config:={decide:=true}) only [t,u,b127c,b12ac,Result.toState_getReg,Result.toState_getMem,
    b127cSym.res,b12acSym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,sp,PacketQuery.sp,PacketQuery.src,PacketCopy.cell,lo,hi,tree,counter,factor,base,first,stop,inc,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals try (fin_cases i <;> decide)
#print axioms form
end ShrincsGolfCandidate.Caps2833.KG.HeaderShort
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.ShortPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
noncomputable def site : GroupBatch.Site where
  size := 258
  bounded := by decide
  regs := clob
  Ready := Ready
  after := endState
  once := run
  next := nextReady
  frame := registers
  write := write
  away := away

#print axioms site
end ShrincsGolfCandidate.Caps2833.KG.ShortPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def copy (s : MachineState) (a : BitVec 256) := seg137c (writeHash s a)
def bump (s : MachineState) (a : BitVec 256) := seg139c (copy s a)
def post (s : MachineState) (a : BitVec 256) := seg13ac (bump s a)

theorem access (s : MachineState) (i : Nat) (hi : i<150) (stack : s.getReg .x2=sp) (tape : s.getReg .x13=cell i) :
  seg137cSym.res.obligs s := by
  have p := show 0x160000+32*i+32<2^64 by omega
  simp [Result.obligs,Oblig.all,seg137cSym.res,Oblig.holds,E.eval,Addr.eval,stack,tape,sp,cell,
    accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat] <;>
    (repeat' apply And.intro) <;> first | omega | (intro h;have e:=congrArg BitVec.toNat h;simp [BitVec.toNat_add,BitVec.toNat_ofNat] at e;omega)

theorem steps (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<150) (pc : s.pc=0x1378#64)
    (stack : s.getReg .x2=sp) (tape : s.getReg .x13=cell i) :
  Steps keygenImage (writeHash s a) 13 13 (post s a) := by
  have h1 := seg137c_steps (writeHash s a) (by rw [writeHash_pc,pc];rfl) (access _ i hi (by simpa using stack) (by simpa using tape))
  have sp' : (copy s a).getReg .x2=sp := (show (copy s a).getReg .x2=s.getReg .x2 from rfl).trans stack
  have h2 := seg139c_steps (copy s a) rfl (by simp [Result.obligs,Oblig.all,seg139cSym.res,Oblig.holds,E.eval,Addr.eval,sp',sp] <;> decide)
  exact (h1.trans h2).trans (seg13ac_steps (bump s a) rfl (by trivial))

private theorem copied (u : MachineState) (p : Word) (a : BitVec 256) (stack : u.getReg .x2=sp)
  (raw : u.getReg .x13=p) (m0 : u.getMem dst=a.extractLsb' 0 64) (m1 : u.getMem (dst+8)=a.extractLsb' 64 64)
  (m2 : u.getMem (dst+16)=a.extractLsb' 128 64) (m3 : u.getMem (dst+24)=a.extractLsb' 192 64) :
  ∀ x,(seg137c u).getMem x=(writes u p a).getMem x := by
  intro x
  simp only [seg137c,Result.toState_getMem,seg137cSym.res,memEval,Addr.eval,E.eval,stack,raw,BinOp.eval,BitVec.add_zero]
  change (if x=p then u.getMem dst else if x=p+8 then u.getMem (dst+8) else if x=p+16 then u.getMem (dst+16) else if x=p+24 then u.getMem (dst+24) else u.getMem x)=_
  rw [m0,m1,m2,m3]
  have rd (v : MachineState) (a w x : Word) :
      (v.setMem a w).getMem x = if x=a then w else v.getMem x := by
    by_cases h : x=a
    · subst x;rw [if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg h,MachineState.getMem_setMem_ne h]
  simp only [writes,rd]

theorem copied_answer (s : MachineState) (a : BitVec 256) (i : Nat) (stack : s.getReg .x2=sp)
    (tape : s.getReg .x13=cell i) (destination : s.getReg .x12=dst) :
  ∀ x,(copy s a).getMem x=(writes (writeHash s a) (cell i) a).getMem x := by
  have m:=writeHash_getMem_words s a;rw [destination] at m
  exact copied _ _ _ ((writeHash_getReg _ _ _).trans stack) ((writeHash_getReg _ _ _).trans tape) m.1 m.2.1 m.2.2.1 m.2.2.2

theorem control (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<150)
    (tape : s.getReg .x13=cell i) (endPtr : s.getReg .x15=cell 150) :
    (post s a).getReg .x13=cell (i+1) ∧ (post s a).pc=if i+1=150 then 0x13b0#64 else 0x1368#64 := by
  have eq : cell i+32#64=cell (i+1) := by
    apply BitVec.eq_of_toNat_eq; simp [cell,BitVec.toNat_add];omega
  have tp : (post s a).getReg .x13=s.getReg .x13+32#64:=rfl
  refine ⟨tp.trans (tape ▸ eq),?_⟩
  change (if (s.getReg .x13+32#64 != s.getReg .x15) then 0x1368#64 else 0x13b0#64)=_
  rw [tape,endPtr,eq]
  by_cases h : i+1=150
  · simp [h]
  · have ne : cell (i+1) ≠ cell 150 := by
      intro e;have k:=congrArg BitVec.toNat e; simp [cell] at k;omega
    simp [h,ne]


#print axioms copied_answer
#print axioms control
end ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
open PacketFrame (cellWord cell_nat write_ne)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def endState (s : MachineState) (a : BitVec 256) := post (b1368 s) a
def nextMemory (s : MachineState) (i : Nat) (a : BitVec 256) :=
  (writes (writeHash (b1368 s) a) (cell i) a).setMem src (s.getMem src+s.getReg .x14)

private theorem separate (i : Nat) (hi : i<150) (k : Fin 4) : src≠cellWord i k := by
  intro e;have h:=congrArg BitVec.toNat e;rw [cell_nat _ (by omega) _] at h
  change 0xdfff28=_ at h
  have:=k.isLt;omega

theorem memory (s : MachineState) (i : Nat) (hi : i<150) (ans : BitVec 256)
  (stack : s.getReg .x2=sp) (tape : s.getReg .x13=cell i) : 
  ∀ x,(endState s ans).getMem x=(nextMemory s i ans).getMem x := by
  let u:=b1368 s
  have d : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [stack];rfl
  have copied:=copied_answer u ans i stack tape d
  have head : (copy u ans).getMem src=s.getMem src := by
    rw [copied,write_ne _ _ _ _ (separate i hi)]
    exact writeHash_getMem_ne u ans src (by rw [d];decide) (by rw [d];decide) (by rw [d];decide) (by rw [d];decide)
  have ptr : (copy u ans).getReg .x2=sp := (show (copy u ans).getReg .x2=s.getReg .x2 from rfl).trans stack
  intro x
  change (if x=(copy u ans).getReg .x2+72#64 then
    (copy u ans).getMem ((copy u ans).getReg .x2+72#64)+(copy u ans).getReg .x14 else (copy u ans).getMem x)=_
  rw [ptr,show sp+72#64=src from rfl,head]
  by_cases hx : x=src
  · subst x;rw [if_pos rfl];exact (MachineState.getMem_setMem_eq ..).symm
  · rw [if_neg hx,nextMemory,MachineState.getMem_setMem_ne hx,copied]


#print axioms memory
end ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
open PacketFrame (cellWord dataWord cell_nat cell_disjoint write_ne write_at)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
structure Ready (s : MachineState) (sk : SecretKey) (origin i : Nat) : Prop where
  pc : s.pc = if i=150 then 0x13b0#64 else 0x1368#64
  input : PacketQuery.Input s sk 3 0 (origin+i)
  tape : s.getReg .x13=cell i
  stop : s.getReg .x15=cell 150
  bump : s.getReg .x14=4096#64

def Outside (i : Nat) (x : Word) : Prop :=
  x≠src ∧ (∀ k : Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val)) ∧ ∀ k : Fin 4,x≠cellWord i k

abbrev clob : List Reg := [.x5,.x10,.x11,.x12,.x13]

theorem registers (s : MachineState) (a : BitVec 256) : RegsPreserved clob s (endState s a) := by
  intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl

theorem away (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<150) (a : BitVec 256)
    (ready : Ready s sk origin i) (x : Word) (ho : Outside i x) : (endState s a).getMem x=s.getMem x := by
  obtain ⟨header,scratch,tape⟩:=ho
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne header,write_ne _ _ _ _ tape]
  let u:=b1368 s
  have ds : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [ready.input.ptr];rfl
  change (writeHash u a).getMem x=s.getMem x
  exact writeHash_getMem_ne u a x (ds ▸ scratch 0) (ds ▸ scratch 1) (ds ▸ scratch 2) (ds ▸ scratch 3)

theorem write (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<150) (a : BitVec 256)
    (ready : Ready s sk origin i) (k : Fin 4) : (endState s a).getMem (cellWord i k)=dataWord a k := by
  have h : cellWord i k ≠ src := by
    intro e;have j:=congrArg BitVec.toNat e;rw [cell_nat _ (by omega) _] at j;change _=0xdfff28 at j;have:=k.isLt;omega
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne h,write_at _ _ _ (by omega)]

private theorem bump_tag (i : Nat) :
    BitVec.ofNat 64 (45+256*3+4096*i)+4096#64=BitVec.ofNat 64 (45+256*3+4096*(i+1)) :=by
  change BitVec.ofNat 64 (45+256*3+4096*i)+BitVec.ofNat 64 4096=_
  rw [←BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem nextReady (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<150) (a : BitVec 256)
    (ready : Ready s sk origin i) : Ready (endState s a) sk origin (i+1) := by
  have ctl:=control (b1368 s) a i hi ready.tape ready.stop
  have hd : (endState s a).getMem src=BitVec.ofNat 64 (45+256*3+4096*(origin+(i+1))) := by
    have tag : s.getMem src=BitVec.ofNat 64 (45+256*3+4096*(origin+i)) :=ready.input.addr
    rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_eq,tag,ready.bump]
    exact bump_tag (origin+i)
  have rest (j : Fin 7) : (endState s a).getMem (src+BitVec.ofNat 64 (8*(j.val+1)))=s.getMem (src+BitVec.ofNat 64 (8*(j.val+1))) := by
    apply away _ _ _ _ hi _ ready
    have ext : (src+BitVec.ofNat 64 (8*(j.val+1))).toNat=0xdfff28+8*(j.val+1) := by have:=j.isLt;simp [src,BitVec.toNat_add];omega
    refine ⟨?_,?_,?_⟩
    · intro e;have t:=congrArg BitVec.toNat e;rw [ext] at t;change _=0xdfff28 at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext] at t;have:=k.isLt;simp [dst,BitVec.toNat_add] at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext,cell_nat _ (by omega) _] at t;have:=k.isLt;omega
  exact ⟨ctl.2,⟨ready.input.ptr,hd,(rest 0).trans ready.input.treeId,(rest 1).trans ready.input.key0,
    (rest 2).trans ready.input.key1,(rest 3).trans ready.input.z0,(rest 4).trans ready.input.z1,
    (rest 5).trans ready.input.z2,(rest 6).trans ready.input.z3⟩,ctl.1,ready.stop,ready.bump⟩

theorem run (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<150) (r : Ready s sk origin i) :
    SimRun keygenImage s (Signer.ask (Logical.privateQuery sk 45 3 0 (origin+i))) 18
      (fun t a c=>t=endState s a ∧ c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have pc:=r.pc;rw [if_neg (by omega)] at pc
  have h:=PacketQuery.tail296 s pc sk 3 0 (origin+i) r.input
  apply h.then_steps_var (M:=13)
  rintro t a c ⟨rfl,_,_,_,_,_,_,_,rfl⟩ _
  have ordinary:=steps (b1368 s) a i hi rfl r.input.ptr r.tape
  exact ⟨13,13,_,by decide,ordinary,rfl,rfl⟩


#print axioms run
#print axioms nextReady
end ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.HeaderTail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open HeaderCode
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState) (sk:SecretKey) (pc:s.pc=0x1320#64) (sp:s.getReg .x2=PacketQuery.sp)
    (tree:s.getReg .x18=0#64) (lo:s.getMem 0#64=sk.extractLsb' 0 64) (hi:s.getMem 8#64=sk.extractLsb' 64 64)
    (top:s.getMem 0xdffef8#64=768#64) :
    let t:=b1350 (b1320 s)
    Steps keygenImage s 18 18 t ∧ Tail296Packet.Ready t sk (3120) 0 ∧ RegsPreserved [.x10,.x13,.x14,.x15,.x25] s t ∧
    (∀ x:Word,(x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64 ∨ x=0xdffef8#64)→t.getMem x=s.getMem x) ∧ t.getReg .x25=768#64 :=by
  let u:=b1320 s
  let t:=b1350 u
  have spU:u.getReg .x2=PacketQuery.sp:=sp
  have U:Steps keygenImage s _ _ u:=b1320_steps s pc (by simp [Result.obligs,b1320Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,PacketQuery.sp] <;> decide)
  have T:Steps keygenImage u _ _ t:=b1350_steps u rfl (by simp [Result.obligs,b1350Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,PacketQuery.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64 ∨ x=0xdffef8#64) : t.getMem x=s.getMem x:=by
    have once (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b1320 v).getMem x=v.getMem x:=by
      change memEval v b1320Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1320Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    have twice (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b1350 v).getMem x=v.getMem x:=by
      change memEval v b1350Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1350Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    exact (twice u spU).trans (once s sp)
  have R:RegsPreserved [.x10,.x13,.x14,.x15,.x25] s t:=fun q h =>
    (SymState.regsPreserved (st:=b1350Sym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b1320Sym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,⟨rfl,⟨sp,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,R,frame,?_⟩
  all_goals simp (config:={decide:=true}) only [t,u,b1320,b1350,Result.toState_getReg,Result.toState_getMem,
    b1320Sym.res,b1350Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,sp,PacketQuery.sp,PacketQuery.src,PacketCopy.cell,lo,hi,tree,top,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals rw [show 14679776#64+24#64=0xdffef8#64 by decide,top] <;> rfl
#print axioms form
end ShrincsGolfCandidate.Caps2833.KG.HeaderTail296
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
noncomputable def site : GroupBatch.Site where
  size := 150
  bounded := by decide
  regs := clob
  Ready := Ready
  after := endState
  once := run
  next := nextReady
  frame := registers
  write := write
  away := away

#print axioms site
end ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def copy (s : MachineState) (a : BitVec 256) := seg120c (writeHash s a)
def bump (s : MachineState) (a : BitVec 256) := seg122c (copy s a)
def post (s : MachineState) (a : BitVec 256) := seg123c (bump s a)

theorem access (s : MachineState) (i : Nat) (hi : i<24) (stack : s.getReg .x2=sp) (tape : s.getReg .x13=cell i) :
  seg120cSym.res.obligs s := by
  have p := show 0x160000+32*i+32<2^64 by omega
  simp [Result.obligs,Oblig.all,seg120cSym.res,Oblig.holds,E.eval,Addr.eval,stack,tape,sp,cell,
    accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat] <;>
    (repeat' apply And.intro) <;> first | omega | (intro h;have e:=congrArg BitVec.toNat h;simp [BitVec.toNat_add,BitVec.toNat_ofNat] at e;omega)

theorem steps (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<24) (pc : s.pc=0x1208#64)
    (stack : s.getReg .x2=sp) (tape : s.getReg .x13=cell i) :
  Steps keygenImage (writeHash s a) 13 13 (post s a) := by
  have h1 := seg120c_steps (writeHash s a) (by rw [writeHash_pc,pc];rfl) (access _ i hi (by simpa using stack) (by simpa using tape))
  have sp' : (copy s a).getReg .x2=sp := (show (copy s a).getReg .x2=s.getReg .x2 from rfl).trans stack
  have h2 := seg122c_steps (copy s a) rfl (by simp [Result.obligs,Oblig.all,seg122cSym.res,Oblig.holds,E.eval,Addr.eval,sp',sp] <;> decide)
  exact (h1.trans h2).trans (seg123c_steps (bump s a) rfl (by trivial))

private theorem copied (u : MachineState) (p : Word) (a : BitVec 256) (stack : u.getReg .x2=sp)
  (raw : u.getReg .x13=p) (m0 : u.getMem dst=a.extractLsb' 0 64) (m1 : u.getMem (dst+8)=a.extractLsb' 64 64)
  (m2 : u.getMem (dst+16)=a.extractLsb' 128 64) (m3 : u.getMem (dst+24)=a.extractLsb' 192 64) :
  ∀ x,(seg120c u).getMem x=(writes u p a).getMem x := by
  intro x
  simp only [seg120c,Result.toState_getMem,seg120cSym.res,memEval,Addr.eval,E.eval,stack,raw,BinOp.eval,BitVec.add_zero]
  change (if x=p then u.getMem dst else if x=p+8 then u.getMem (dst+8) else if x=p+16 then u.getMem (dst+16) else if x=p+24 then u.getMem (dst+24) else u.getMem x)=_
  rw [m0,m1,m2,m3]
  have rd (v : MachineState) (a w x : Word) :
      (v.setMem a w).getMem x = if x=a then w else v.getMem x := by
    by_cases h : x=a
    · subst x;rw [if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg h,MachineState.getMem_setMem_ne h]
  simp only [writes,rd]

theorem copied_answer (s : MachineState) (a : BitVec 256) (i : Nat) (stack : s.getReg .x2=sp)
    (tape : s.getReg .x13=cell i) (destination : s.getReg .x12=dst) :
  ∀ x,(copy s a).getMem x=(writes (writeHash s a) (cell i) a).getMem x := by
  have m:=writeHash_getMem_words s a;rw [destination] at m
  exact copied _ _ _ ((writeHash_getReg _ _ _).trans stack) ((writeHash_getReg _ _ _).trans tape) m.1 m.2.1 m.2.2.1 m.2.2.2

theorem control (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<24)
    (tape : s.getReg .x13=cell i) (endPtr : s.getReg .x15=cell 24) :
    (post s a).getReg .x13=cell (i+1) ∧ (post s a).pc=if i+1=24 then 0x1240#64 else 0x11f8#64 := by
  have eq : cell i+32#64=cell (i+1) := by
    apply BitVec.eq_of_toNat_eq; simp [cell,BitVec.toNat_add];omega
  have tp : (post s a).getReg .x13=s.getReg .x13+32#64:=rfl
  refine ⟨tp.trans (tape ▸ eq),?_⟩
  change (if (s.getReg .x13+32#64 != s.getReg .x15) then 0x11f8#64 else 0x1240#64)=_
  rw [tape,endPtr,eq]
  by_cases h : i+1=24
  · simp [h]
  · have ne : cell (i+1) ≠ cell 24 := by
      intro e;have k:=congrArg BitVec.toNat e; simp [cell] at k;omega
    simp [h,ne]


#print axioms copied_answer
#print axioms control
end ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
open PacketFrame (cellWord cell_nat write_ne)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def endState (s : MachineState) (a : BitVec 256) := post (b11f8 s) a
def nextMemory (s : MachineState) (i : Nat) (a : BitVec 256) :=
  (writes (writeHash (b11f8 s) a) (cell i) a).setMem src (s.getMem src+s.getReg .x14)

private theorem separate (i : Nat) (hi : i<24) (k : Fin 4) : src≠cellWord i k := by
  intro e;have h:=congrArg BitVec.toNat e;rw [cell_nat _ (by omega) _] at h
  change 0xdfff28=_ at h
  have:=k.isLt;omega

theorem memory (s : MachineState) (i : Nat) (hi : i<24) (ans : BitVec 256)
  (stack : s.getReg .x2=sp) (tape : s.getReg .x13=cell i) : 
  ∀ x,(endState s ans).getMem x=(nextMemory s i ans).getMem x := by
  let u:=b11f8 s
  have d : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [stack];rfl
  have copied:=copied_answer u ans i stack tape d
  have head : (copy u ans).getMem src=s.getMem src := by
    rw [copied,write_ne _ _ _ _ (separate i hi)]
    exact writeHash_getMem_ne u ans src (by rw [d];decide) (by rw [d];decide) (by rw [d];decide) (by rw [d];decide)
  have ptr : (copy u ans).getReg .x2=sp := (show (copy u ans).getReg .x2=s.getReg .x2 from rfl).trans stack
  intro x
  change (if x=(copy u ans).getReg .x2+72#64 then
    (copy u ans).getMem ((copy u ans).getReg .x2+72#64)+(copy u ans).getReg .x14 else (copy u ans).getMem x)=_
  rw [ptr,show sp+72#64=src from rfl,head]
  by_cases hx : x=src
  · subst x;rw [if_pos rfl];exact (MachineState.getMem_setMem_eq ..).symm
  · rw [if_neg hx,nextMemory,MachineState.getMem_setMem_ne hx,copied]


#print axioms memory
end ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
open PacketFrame (cellWord dataWord cell_nat cell_disjoint write_ne write_at)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
structure Ready (s : MachineState) (sk : SecretKey) (origin i : Nat) : Prop where
  pc : s.pc = if i=24 then 0x1240#64 else 0x11f8#64
  input : PacketQuery.Input s sk 3 0 (origin+i)
  tape : s.getReg .x13=cell i
  stop : s.getReg .x15=cell 24
  bump : s.getReg .x14=4096#64

def Outside (i : Nat) (x : Word) : Prop :=
  x≠src ∧ (∀ k : Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val)) ∧ ∀ k : Fin 4,x≠cellWord i k

abbrev clob : List Reg := [.x5,.x10,.x11,.x12,.x13]

theorem registers (s : MachineState) (a : BitVec 256) : RegsPreserved clob s (endState s a) := by
  intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl

theorem away (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<24) (a : BitVec 256)
    (ready : Ready s sk origin i) (x : Word) (ho : Outside i x) : (endState s a).getMem x=s.getMem x := by
  obtain ⟨header,scratch,tape⟩:=ho
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne header,write_ne _ _ _ _ tape]
  let u:=b11f8 s
  have ds : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [ready.input.ptr];rfl
  change (writeHash u a).getMem x=s.getMem x
  exact writeHash_getMem_ne u a x (ds ▸ scratch 0) (ds ▸ scratch 1) (ds ▸ scratch 2) (ds ▸ scratch 3)

theorem write (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<24) (a : BitVec 256)
    (ready : Ready s sk origin i) (k : Fin 4) : (endState s a).getMem (cellWord i k)=dataWord a k := by
  have h : cellWord i k ≠ src := by
    intro e;have j:=congrArg BitVec.toNat e;rw [cell_nat _ (by omega) _] at j;change _=0xdfff28 at j;have:=k.isLt;omega
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne h,write_at _ _ _ (by omega)]

private theorem bump_tag (i : Nat) :
    BitVec.ofNat 64 (45+256*3+4096*i)+4096#64=BitVec.ofNat 64 (45+256*3+4096*(i+1)) :=by
  change BitVec.ofNat 64 (45+256*3+4096*i)+BitVec.ofNat 64 4096=_
  rw [←BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem nextReady (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<24) (a : BitVec 256)
    (ready : Ready s sk origin i) : Ready (endState s a) sk origin (i+1) := by
  have ctl:=control (b11f8 s) a i hi ready.tape ready.stop
  have hd : (endState s a).getMem src=BitVec.ofNat 64 (45+256*3+4096*(origin+(i+1))) := by
    have tag : s.getMem src=BitVec.ofNat 64 (45+256*3+4096*(origin+i)) :=ready.input.addr
    rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_eq,tag,ready.bump]
    exact bump_tag (origin+i)
  have rest (j : Fin 7) : (endState s a).getMem (src+BitVec.ofNat 64 (8*(j.val+1)))=s.getMem (src+BitVec.ofNat 64 (8*(j.val+1))) := by
    apply away _ _ _ _ hi _ ready
    have ext : (src+BitVec.ofNat 64 (8*(j.val+1))).toNat=0xdfff28+8*(j.val+1) := by have:=j.isLt;simp [src,BitVec.toNat_add];omega
    refine ⟨?_,?_,?_⟩
    · intro e;have t:=congrArg BitVec.toNat e;rw [ext] at t;change _=0xdfff28 at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext] at t;have:=k.isLt;simp [dst,BitVec.toNat_add] at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext,cell_nat _ (by omega) _] at t;have:=k.isLt;omega
  exact ⟨ctl.2,⟨ready.input.ptr,hd,(rest 0).trans ready.input.treeId,(rest 1).trans ready.input.key0,
    (rest 2).trans ready.input.key1,(rest 3).trans ready.input.z0,(rest 4).trans ready.input.z1,
    (rest 5).trans ready.input.z2,(rest 6).trans ready.input.z3⟩,ctl.1,ready.stop,ready.bump⟩

theorem run (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<24) (r : Ready s sk origin i) :
    SimRun keygenImage s (Signer.ask (Logical.privateQuery sk 45 3 0 (origin+i))) 18
      (fun t a c=>t=endState s a ∧ c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have pc:=r.pc;rw [if_neg (by omega)] at pc
  have h:=PacketQuery.tail44 s pc sk 3 0 (origin+i) r.input
  apply h.then_steps_var (M:=13)
  rintro t a c ⟨rfl,_,_,_,_,_,_,_,rfl⟩ _
  have ordinary:=steps (b11f8 s) a i hi rfl r.input.ptr r.tape
  exact ⟨13,13,_,by decide,ordinary,rfl,rfl⟩


#print axioms run
#print axioms nextReady
end ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.HeaderTail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open HeaderCode
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState) (sk:SecretKey) (pc:s.pc=0x11b4#64) (sp:s.getReg .x2=PacketQuery.sp)
    (tree:s.getReg .x18=0#64) (lo:s.getMem 0#64=sk.extractLsb' 0 64) (hi:s.getMem 8#64=sk.extractLsb' 64 64)
    (top:s.getReg .x27=768#64) :
    let t:=b11e4 (b11b4 s)
    Steps keygenImage s 17 17 t ∧ Tail44Packet.Ready t sk (1290) 0 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
    (∀ x:Word,(x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64)→t.getMem x=s.getMem x) ∧ t.getMem 0xdffef8#64=768#64 :=by
  let u:=b11b4 s
  let t:=b11e4 u
  have spU:u.getReg .x2=PacketQuery.sp:=sp
  have U:Steps keygenImage s _ _ u:=b11b4_steps s pc (by simp [Result.obligs,b11b4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,PacketQuery.sp] <;> decide)
  have T:Steps keygenImage u _ _ t:=b11e4_steps u rfl (by simp [Result.obligs,b11e4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,PacketQuery.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64) : t.getMem x=s.getMem x:=by
    have once (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b11b4 v).getMem x=v.getMem x:=by
      change memEval v b11b4Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b11b4Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    have twice (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b11e4 v).getMem x=v.getMem x:=by
      change memEval v b11e4Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b11e4Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    exact (twice u spU).trans (once s sp)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b11e4Sym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b11b4Sym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,⟨rfl,⟨sp,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,R,frame,?_⟩
  all_goals simp (config:={decide:=true}) only [t,u,b11b4,b11e4,Result.toState_getReg,Result.toState_getMem,
    b11b4Sym.res,b11e4Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,sp,PacketQuery.sp,PacketQuery.src,PacketCopy.cell,lo,hi,tree,top,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals first | rfl | (fin_cases i <;> decide)
#print axioms form
end ShrincsGolfCandidate.Caps2833.KG.HeaderTail44
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
noncomputable def site : GroupBatch.Site where
  size := 24
  bounded := by decide
  regs := clob
  Ready := Ready
  after := endState
  once := run
  next := nextReady
  frame := registers
  write := write
  away := away

#print axioms site
end ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TapeBytes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketFrame PacketCopy
set_option autoImplicit false
set_option maxHeartbeats 260000

theorem slice (raw : BitVec 256) (k : Fin 4) (b : Fin 8) :
    extractByte (dataWord raw k) b = raw.extractLsb' (64*k.val+8*b.val) 8 :=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  have br:=b.isLt
  have h : b.val*8+i<64:=by omega
  rw [extractByte_getLsbD]
  simp only [dataWord,BitVec.getLsbD_extractLsb',hi,h,decide_true,Bool.true_and]
  congr 1;omega

/-- Raw little-endian alignment of the 32-byte oracle result on the actual keygen tape. -/
theorem byte (s : MachineState) (i : Nat) (a : BitVec 256) (hi : i<258) (b : Fin 32)
    (rep : ∀ k : Fin 4,s.getMem (cellWord i k)=dataWord a k) :
    s.getByte (cell i+BitVec.ofNat 64 b.val)=a.extractLsb' (8*b.val) 8 :=by
  let k : Fin 4:=⟨b.val/8,by have:=b.isLt;omega⟩
  let j : Fin 8:=⟨b.val%8,Nat.mod_lt _ (by decide)⟩
  have adr : (cell i).toNat=0x160000+32*i :=by simp [cell,BitVec.toNat_ofNat];omega
  have select : 8*k.val+j.val=b.val:=by dsimp only [k,j];omega
  have hb:=b.isLt
  have load:=getByte_aligned_eq s (cell i) (by omega) k j j.isLt (by omega)
  rw [select,BitVec.ofNat_add,BitVec.ofNat_toNat] at load
  have atSlot : cell i+BitVec.ofNat 64 (8*k.val)=cellWord i k:=rfl
  rw [atSlot,rep,slice] at load
  have bit : 64*k.val+8*j.val=8*b.val:=by omega
  simpa only [bit,BitVec.setWidth_eq] using load

theorem join4 (a : BitVec 256) (start : Nat) :
    a.extractLsb' (start+24) 8 ++ a.extractLsb' (start+16) 8 ++
    a.extractLsb' (start+8) 8 ++ a.extractLsb' start 8 = a.extractLsb' start 32 :=by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega : start+24=(start+16)+8),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega : start+16=(start+8)+8),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl]

#print axioms byte
#print axioms join4
end ShrincsGolfCandidate.Caps2833.KG.TapeBytes
end
