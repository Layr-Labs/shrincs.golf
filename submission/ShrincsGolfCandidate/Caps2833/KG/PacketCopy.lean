import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode
import ShrincsGolfCandidate.Caps2833.PacketZeroKeygen
import ShrincsGolfCandidate.Caps2833.Signer.Ordered

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.PacketCopy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests KG.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def sp : Word := 0xdffee0#64
def src : Word := 0xdfff28#64
def dst : Word := 0xdfff08#64
def cell (i : Nat) : Word := .ofNat 64 (0x160000+32*i)

def writes (s : MachineState) (p : Word) (ans : BitVec 256) : MachineState :=
  let s3:=s.setMem (p+24) (ans.extractLsb' 192 64)
  let s2:=s3.setMem (p+16) (ans.extractLsb' 128 64)
  let s1:=s2.setMem (p+8) (ans.extractLsb' 64 64)
  s1.setMem p (ans.extractLsb' 0 64)

def copy (s : MachineState) (a : BitVec 256) := b1160 (writeHash s a)
def bump (s : MachineState) (a : BitVec 256) := b1180 (copy s a)
def post (s : MachineState) (a : BitVec 256) := b1190 (bump s a)

theorem access (s : MachineState) (i : Nat) (hi : i<258) (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) :
  b1160Sym.res.obligs s := by
  have p := show 0x160000+32*i+32<2^64 by omega
  simp [Result.obligs,Oblig.all,b1160Sym.res,Oblig.holds,E.eval,Addr.eval,stack,tape,sp,cell,
    accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat] <;>
    (repeat' apply And.intro) <;> first | omega | (intro h;have e:=congrArg BitVec.toNat h;simp [BitVec.toNat_add,BitVec.toNat_ofNat] at e;omega)

theorem steps (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<258) (pc : s.pc=0x115c#64)
    (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) :
  Steps keygenImage (writeHash s a) 13 13 (post s a) := by
  have h1 := b1160_steps (writeHash s a) (by rw [writeHash_pc,pc];rfl) (access _ i hi (by simpa using stack) (by simpa using tape))
  have sp' : (copy s a).getReg .x2=sp := (show (copy s a).getReg .x2=s.getReg .x2 from rfl).trans stack
  have h2 := b1180_steps (copy s a) rfl (by simp [Result.obligs,Oblig.all,b1180Sym.res,Oblig.holds,E.eval,Addr.eval,sp',sp] <;> decide)
  exact (h1.trans h2).trans (b1190_steps (bump s a) rfl (by trivial))

private theorem copied (u : MachineState) (p : Word) (a : BitVec 256) (stack : u.getReg .x2=sp)
  (raw : u.getReg .x14=p) (m0 : u.getMem dst=a.extractLsb' 0 64) (m1 : u.getMem (dst+8)=a.extractLsb' 64 64)
  (m2 : u.getMem (dst+16)=a.extractLsb' 128 64) (m3 : u.getMem (dst+24)=a.extractLsb' 192 64) :
  ∀ x,(b1160 u).getMem x=(writes u p a).getMem x := by
  intro x
  simp only [b1160,Result.toState_getMem,b1160Sym.res,memEval,Addr.eval,E.eval,stack,raw,BinOp.eval,BitVec.add_zero]
  change (if x=p then u.getMem dst else if x=p+8 then u.getMem (dst+8) else if x=p+16 then u.getMem (dst+16) else if x=p+24 then u.getMem (dst+24) else u.getMem x)=_
  rw [m0,m1,m2,m3]
  have rd (v : MachineState) (a w x : Word) :
      (v.setMem a w).getMem x = if x=a then w else v.getMem x := by
    by_cases h : x=a
    · subst x;rw [if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg h,MachineState.getMem_setMem_ne h]
  simp only [writes,rd]

theorem copied_answer (s : MachineState) (a : BitVec 256) (i : Nat) (stack : s.getReg .x2=sp)
    (tape : s.getReg .x14=cell i) (destination : s.getReg .x12=dst) :
  ∀ x,(copy s a).getMem x=(writes (writeHash s a) (cell i) a).getMem x := by
  have m:=writeHash_getMem_words s a;rw [destination] at m
  exact copied _ _ _ ((writeHash_getReg _ _ _).trans stack) ((writeHash_getReg _ _ _).trans tape) m.1 m.2.1 m.2.2.1 m.2.2.2

theorem control (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<258)
    (tape : s.getReg .x14=cell i) (endPtr : s.getReg .x8=cell 258) :
    (post s a).getReg .x14=cell (i+1) ∧ (post s a).pc=if i+1=258 then 0x1194#64 else 0x114c#64 := by
  have eq : cell i+32#64=cell (i+1) := by
    apply BitVec.eq_of_toNat_eq; simp [cell,BitVec.toNat_add];omega
  have tp : (post s a).getReg .x14=s.getReg .x14+32#64:=rfl
  refine ⟨tp.trans (tape ▸ eq),?_⟩
  change (if (s.getReg .x14+32#64 != s.getReg .x8) then 0x114c#64 else 0x1194#64)=_
  rw [tape,endPtr,eq]
  by_cases h : i+1=258
  · simp [h]
  · have ne : cell (i+1) ≠ cell 258 := by
      intro e;have k:=congrArg BitVec.toNat e; simp [cell] at k;omega
    simp [h,ne]

#print axioms steps
#print axioms copied_answer
end ShrincsGolfCandidate.Caps2833.KG.PacketCopy
end

section

namespace ShrincsGolfCandidate.Caps2833.KG.PacketQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.KG.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffee0#64
abbrev src : Word := sp+72
abbrev dst : Word := sp+40

structure Input (s : MachineState) (sk : SecretKey) (l tree i : Nat) : Prop where
  ptr : s.getReg .x2=sp
  addr : s.getMem src=BitVec.ofNat 64 (45+256*l+4096*i)
  treeId : s.getMem (src+8)=BitVec.ofNat 64 tree
  key0 : s.getMem (src+16)=sk.extractLsb' 0 64
  key1 : s.getMem (src+24)=sk.extractLsb' 64 64
  z0 : s.getMem (src+32)=0
  z1 : s.getMem (src+40)=0
  z2 : s.getMem (src+48)=0
  z3 : s.getMem (src+56)=0

/-- The top tree repeats exactly this direct packet request for every 32-byte block of every full group. -/
theorem query (s : MachineState) (pc : s.pc=0x114c#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun keygenImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b114c s) ans ∧ t.pc=0x1160 ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b114c s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+72=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b114c_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b115c_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms query
end ShrincsGolfCandidate.Caps2833.KG.PacketQuery
end

section

namespace ShrincsGolfCandidate.Caps2833.KG.PacketQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem tail44 (s : MachineState) (pc : s.pc=0x11f8#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun keygenImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b11f8 s) ans ∧ t.pc=0x120c ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b11f8 s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+72=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b11f8_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b1208_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms tail44
theorem short512 (s : MachineState) (pc : s.pc=0x12b8#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun keygenImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b12b8 s) ans ∧ t.pc=0x12cc ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b12b8 s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+72=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b12b8_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b12c8_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms short512
theorem tail296 (s : MachineState) (pc : s.pc=0x1368#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun keygenImage s (qQuery (Logical.privateQuery sk 45 l tree i)) 5 (fun t ans c=>
      t=writeHash (b1368 s) ans ∧ t.pc=0x137c ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b1368 s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+72=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 45 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b1368_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b1378_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms tail296
end ShrincsGolfCandidate.Caps2833.KG.PacketQuery
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.PacketFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCopy KG.Block
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

def endState (s : MachineState) (a : BitVec 256) := post (b114c s) a

def cellWord (i : Nat) (k : Fin 4) := cell i + BitVec.ofNat 64 (8*k.val)
def dataWord (a : BitVec 256) (k : Fin 4) := a.extractLsb' (64*k.val) 64

theorem cell_nat (i : Nat) (hi : i<258) (k : Fin 4) : (cellWord i k).toNat=0x160000+32*i+8*k.val := by
  have:=k.isLt;simp only [cellWord,cell,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem cell_disjoint (i j : Nat) (hi : i<258) (hj : j<258) (k m : Fin 4) :
  cellWord i k=cellWord j m ↔ i=j ∧ k=m := by
  constructor
  · intro e;have h:=congrArg BitVec.toNat e;rw [cell_nat i hi k,cell_nat j hj m] at h
    have :=k.isLt;have:=m.isLt;exact ⟨by omega,Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem write_ne (s : MachineState) (a : BitVec 256) (i : Nat) (x : Word)
  (far : ∀ k : Fin 4,x≠cellWord i k) : (writes s (cell i) a).getMem x = s.getMem x := by
  have f0:=far 0;have f1:=far 1;have f2:=far 2;have f3:=far 3
  change x≠cell i+0#64 at f0;rw [BitVec.add_zero] at f0
  change x≠cell i+(8:Word) at f1;change x≠cell i+(16:Word) at f2;change x≠cell i+(24:Word) at f3
  simp only [writes,MachineState.getMem_setMem_ne f0,MachineState.getMem_setMem_ne f1,
    MachineState.getMem_setMem_ne f2,MachineState.getMem_setMem_ne f3]

theorem write_at (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<258) (k : Fin 4) :
  (writes s (cell i) a).getMem (cellWord i k)=dataWord a k := by
  have diff (k m : Fin 4) (h : k≠m) : cellWord i k≠cellWord i m :=
    fun e=>h ((cell_disjoint i i hi hi k m).mp e).2
  have f10:=diff 1 0 (by decide); have f20:=diff 2 0 (by decide); have f21:=diff 2 1 (by decide)
  have f30:=diff 3 0 (by decide); have f31:=diff 3 1 (by decide); have f32:=diff 3 2 (by decide)
  have rd (v : MachineState) (p w x : Word) :
      (v.setMem p w).getMem x = if x=p then w else v.getMem x := by
    by_cases h : x=p
    · subst x;rw [if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg h,MachineState.getMem_setMem_ne h]
  have facts (k : Fin 4) : (writes s (cell i) a).getMem (cellWord i k) =
        if cellWord i k=cellWord i 0 then dataWord a 0
        else if cellWord i k=cellWord i 1 then dataWord a 1
        else if cellWord i k=cellWord i 2 then dataWord a 2
        else if cellWord i k=cellWord i 3 then dataWord a 3 else s.getMem (cellWord i k) := by
    simp only [writes,rd]
    have z : cellWord i 0=cell i :=by change cell i+0#64=cell i;exact BitVec.add_zero _
    rw [z];rfl
  have inj (k m : Fin 4) : cellWord i k=cellWord i m ↔ k=m :=by
    constructor
    · exact fun h=>((cell_disjoint i i hi hi k m).mp h).2
    · rintro rfl;rfl
  rw [facts]
  simp only [inj]
  by_cases e0 : k=0
  · rw [if_pos e0,e0]
  rw [if_neg e0]
  by_cases e1 : k=1
  · rw [if_pos e1,e1]
  rw [if_neg e1]
  by_cases e2 : k=2
  · rw [if_pos e2,e2]
  rw [if_neg e2]
  have e3 : k=3 :=by fin_cases k <;> first | exact False.elim (e0 rfl) | exact False.elim (e1 rfl) | exact False.elim (e2 rfl) | rfl
  rw [if_pos e3,e3]

def nextMemory (s : MachineState) (i : Nat) (a : BitVec 256) :=
  (writes (writeHash (b114c s) a) (cell i) a).setMem src (s.getMem src+s.getReg .x26)

private theorem separate (i : Nat) (hi : i<258) (k : Fin 4) : src≠cellWord i k := by
  intro e;have h:=congrArg BitVec.toNat e;rw [cell_nat _ hi _] at h
  change 0xdfff28=_ at h
  have:=k.isLt;omega

theorem memory (s : MachineState) (i : Nat) (hi : i<258) (ans : BitVec 256)
  (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) : 
  ∀ x,(endState s ans).getMem x=(nextMemory s i ans).getMem x := by
  let u:=b114c s
  have d : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [stack];rfl
  have copied:=copied_answer u ans i stack tape d
  have head : (copy u ans).getMem src=s.getMem src := by
    rw [copied,write_ne _ _ _ _ (separate i hi)]
    exact writeHash_getMem_ne u ans src (by rw [d];decide) (by rw [d];decide) (by rw [d];decide) (by rw [d];decide)
  have ptr : (copy u ans).getReg .x2=sp := (show (copy u ans).getReg .x2=s.getReg .x2 from rfl).trans stack
  intro x
  change (if x=(copy u ans).getReg .x2+72#64 then
    (copy u ans).getMem ((copy u ans).getReg .x2+72#64)+(copy u ans).getReg .x26 else (copy u ans).getMem x)=_
  rw [ptr,show sp+72#64=src from rfl,head]
  by_cases hx : x=src
  · subst x;rw [if_pos rfl];exact (MachineState.getMem_setMem_eq ..).symm
  · rw [if_neg hx,nextMemory,MachineState.getMem_setMem_ne hx,copied]

#print axioms memory
end ShrincsGolfCandidate.Caps2833.KG.PacketFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.DeepPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def copy (s : MachineState) (a : BitVec 256) := seg1160 (writeHash s a)
def bump (s : MachineState) (a : BitVec 256) := seg1180 (copy s a)
def post (s : MachineState) (a : BitVec 256) := seg1190 (bump s a)

theorem access (s : MachineState) (i : Nat) (hi : i<258) (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) :
  seg1160Sym.res.obligs s := by
  have p := show 0x160000+32*i+32<2^64 by omega
  simp [Result.obligs,Oblig.all,seg1160Sym.res,Oblig.holds,E.eval,Addr.eval,stack,tape,sp,cell,
    accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat] <;>
    (repeat' apply And.intro) <;> first | omega | (intro h;have e:=congrArg BitVec.toNat h;simp [BitVec.toNat_add,BitVec.toNat_ofNat] at e;omega)

theorem steps (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<258) (pc : s.pc=0x115c#64)
    (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) :
  Steps keygenImage (writeHash s a) 13 13 (post s a) := by
  have h1 := seg1160_steps (writeHash s a) (by rw [writeHash_pc,pc];rfl) (access _ i hi (by simpa using stack) (by simpa using tape))
  have sp' : (copy s a).getReg .x2=sp := (show (copy s a).getReg .x2=s.getReg .x2 from rfl).trans stack
  have h2 := seg1180_steps (copy s a) rfl (by simp [Result.obligs,Oblig.all,seg1180Sym.res,Oblig.holds,E.eval,Addr.eval,sp',sp] <;> decide)
  exact (h1.trans h2).trans (seg1190_steps (bump s a) rfl (by trivial))

private theorem copied (u : MachineState) (p : Word) (a : BitVec 256) (stack : u.getReg .x2=sp)
  (raw : u.getReg .x14=p) (m0 : u.getMem dst=a.extractLsb' 0 64) (m1 : u.getMem (dst+8)=a.extractLsb' 64 64)
  (m2 : u.getMem (dst+16)=a.extractLsb' 128 64) (m3 : u.getMem (dst+24)=a.extractLsb' 192 64) :
  ∀ x,(seg1160 u).getMem x=(writes u p a).getMem x := by
  intro x
  simp only [seg1160,Result.toState_getMem,seg1160Sym.res,memEval,Addr.eval,E.eval,stack,raw,BinOp.eval,BitVec.add_zero]
  change (if x=p then u.getMem dst else if x=p+8 then u.getMem (dst+8) else if x=p+16 then u.getMem (dst+16) else if x=p+24 then u.getMem (dst+24) else u.getMem x)=_
  rw [m0,m1,m2,m3]
  have rd (v : MachineState) (a w x : Word) :
      (v.setMem a w).getMem x = if x=a then w else v.getMem x := by
    by_cases h : x=a
    · subst x;rw [if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg h,MachineState.getMem_setMem_ne h]
  simp only [writes,rd]

theorem copied_answer (s : MachineState) (a : BitVec 256) (i : Nat) (stack : s.getReg .x2=sp)
    (tape : s.getReg .x14=cell i) (destination : s.getReg .x12=dst) :
  ∀ x,(copy s a).getMem x=(writes (writeHash s a) (cell i) a).getMem x := by
  have m:=writeHash_getMem_words s a;rw [destination] at m
  exact copied _ _ _ ((writeHash_getReg _ _ _).trans stack) ((writeHash_getReg _ _ _).trans tape) m.1 m.2.1 m.2.2.1 m.2.2.2

theorem control (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<258)
    (tape : s.getReg .x14=cell i) (endPtr : s.getReg .x8=cell 258) :
    (post s a).getReg .x14=cell (i+1) ∧ (post s a).pc=if i+1=258 then 0x1194#64 else 0x114c#64 := by
  have eq : cell i+32#64=cell (i+1) := by
    apply BitVec.eq_of_toNat_eq; simp [cell,BitVec.toNat_add];omega
  have tp : (post s a).getReg .x14=s.getReg .x14+32#64:=rfl
  refine ⟨tp.trans (tape ▸ eq),?_⟩
  change (if (s.getReg .x14+32#64 != s.getReg .x8) then 0x114c#64 else 0x1194#64)=_
  rw [tape,endPtr,eq]
  by_cases h : i+1=258
  · simp [h]
  · have ne : cell (i+1) ≠ cell 258 := by
      intro e;have k:=congrArg BitVec.toNat e; simp [cell] at k;omega
    simp [h,ne]


#print axioms copied_answer
#print axioms control
end ShrincsGolfCandidate.Caps2833.KG.DeepPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.DeepPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
open PacketFrame (cellWord cell_nat write_ne)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def endState (s : MachineState) (a : BitVec 256) := post (b114c s) a
def nextMemory (s : MachineState) (i : Nat) (a : BitVec 256) :=
  (writes (writeHash (b114c s) a) (cell i) a).setMem src (s.getMem src+s.getReg .x26)

private theorem separate (i : Nat) (hi : i<258) (k : Fin 4) : src≠cellWord i k := by
  intro e;have h:=congrArg BitVec.toNat e;rw [cell_nat _ (by omega) _] at h
  change 0xdfff28=_ at h
  have:=k.isLt;omega

theorem memory (s : MachineState) (i : Nat) (hi : i<258) (ans : BitVec 256)
  (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) : 
  ∀ x,(endState s ans).getMem x=(nextMemory s i ans).getMem x := by
  let u:=b114c s
  have d : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [stack];rfl
  have copied:=copied_answer u ans i stack tape d
  have head : (copy u ans).getMem src=s.getMem src := by
    rw [copied,write_ne _ _ _ _ (separate i hi)]
    exact writeHash_getMem_ne u ans src (by rw [d];decide) (by rw [d];decide) (by rw [d];decide) (by rw [d];decide)
  have ptr : (copy u ans).getReg .x2=sp := (show (copy u ans).getReg .x2=s.getReg .x2 from rfl).trans stack
  intro x
  change (if x=(copy u ans).getReg .x2+72#64 then
    (copy u ans).getMem ((copy u ans).getReg .x2+72#64)+(copy u ans).getReg .x26 else (copy u ans).getMem x)=_
  rw [ptr,show sp+72#64=src from rfl,head]
  by_cases hx : x=src
  · subst x;rw [if_pos rfl];exact (MachineState.getMem_setMem_eq ..).symm
  · rw [if_neg hx,nextMemory,MachineState.getMem_setMem_ne hx,copied]


#print axioms memory
end ShrincsGolfCandidate.Caps2833.KG.DeepPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.DeepPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
open PacketFrame (cellWord dataWord cell_nat cell_disjoint write_ne write_at)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
structure Ready (s : MachineState) (sk : SecretKey) (origin i : Nat) : Prop where
  pc : s.pc = if i=258 then 0x1194#64 else 0x114c#64
  input : PacketQuery.Input s sk 3 0 (origin+i)
  tape : s.getReg .x14=cell i
  stop : s.getReg .x8=cell 258
  bump : s.getReg .x26=4096#64

def Outside (i : Nat) (x : Word) : Prop :=
  x≠src ∧ (∀ k : Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val)) ∧ ∀ k : Fin 4,x≠cellWord i k

abbrev clob : List Reg := [.x5,.x10,.x11,.x12,.x14]

theorem registers (s : MachineState) (a : BitVec 256) : RegsPreserved clob s (endState s a) := by
  intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl

theorem away (s : MachineState) (sk : SecretKey) (origin i : Nat) (hi : i<258) (a : BitVec 256)
    (ready : Ready s sk origin i) (x : Word) (ho : Outside i x) : (endState s a).getMem x=s.getMem x := by
  obtain ⟨header,scratch,tape⟩:=ho
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne header,write_ne _ _ _ _ tape]
  let u:=b114c s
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
  have ctl:=control (b114c s) a i hi ready.tape ready.stop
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
  have h:=PacketQuery.query s pc sk 3 0 (origin+i) r.input
  apply h.then_steps_var (M:=13)
  rintro t a c ⟨rfl,_,_,_,_,_,_,_,rfl⟩ _
  have ordinary:=steps (b114c s) a i hi rfl r.input.ptr r.tape
  exact ⟨13,13,_,by decide,ordinary,rfl,rfl⟩


#print axioms run
#print axioms nextReady
end ShrincsGolfCandidate.Caps2833.KG.DeepPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.HeaderDeep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open HeaderCode
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem form (s:MachineState) (sk:SecretKey) (pc:s.pc=0x1114#64) (sp:s.getReg .x2=PacketQuery.sp)
    (tree:s.getReg .x18=0#64) (lo:s.getMem 0#64=sk.extractLsb' 0 64) (hi:s.getMem 8#64=sk.extractLsb' 64 64)
    (i : Fin 5) (counter:s.getReg .x24=.ofNat 64 i.val) (factor:s.getReg .x25=0x102000#64) (base:s.getReg .x21=813#64) (stop:s.getReg .x8=PacketCopy.cell 258) (inc:s.getReg .x26=4096#64) :
    let t:=b1144 (b1114 s)
    Steps keygenImage s 14 17 t ∧ DeepPacket.Ready t sk (258*i.val) 0 ∧ RegsPreserved [.x10,.x13,.x14,.x15] s t ∧
    (∀ x:Word,(x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64 ∨ x=0xdffef8#64)→t.getMem x=s.getMem x) ∧ t.getReg .x13=.ofNat 64 (512*i.val) :=by
  let u:=b1114 s
  let t:=b1144 u
  have spU:u.getReg .x2=PacketQuery.sp:=sp
  have U:Steps keygenImage s _ _ u:=b1114_steps s pc (by simp [Result.obligs,b1114Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,PacketQuery.sp] <;> decide)
  have T:Steps keygenImage u _ _ t:=b1144_steps u rfl (by simp [Result.obligs,b1144Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,spU,PacketQuery.sp] <;> decide)
  have frame (x:Word) (out:x.toNat<0xdffef8 ∨ 0xdfff68≤x.toNat ∨ x=0xdfff00#64 ∨ x=0xdffef8#64) : t.getMem x=s.getMem x:=by
    have once (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b1114 v).getMem x=v.getMem x:=by
      change memEval v b1114Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1114Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    have twice (v:MachineState) (ss:v.getReg .x2=PacketQuery.sp) : (b1144 v).getMem x=v.getMem x:=by
      change memEval v b1144Sym.res.st.mem x=_;apply memEval_eq_of_ne;intro w hw
      simp only [b1144Sym.res,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl
      all_goals simp only [Addr.eval,E.eval,ss];intro e;rw [e] at out;exact absurd out (by decide)
    exact (twice u spU).trans (once s sp)
  have R:RegsPreserved [.x10,.x13,.x14,.x15] s t:=fun q h =>
    (SymState.regsPreserved (st:=b1144Sym.res.st) (by decide) u _ q h).trans (SymState.regsPreserved (st:=b1114Sym.res.st) (by decide) s _ q h)
  refine ⟨U.trans T,⟨rfl,⟨sp,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,R,frame,?_⟩
  all_goals simp (config:={decide:=true}) only [t,u,b1114,b1144,Result.toState_getReg,Result.toState_getMem,
    b1114Sym.res,b1144Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,sp,PacketQuery.sp,PacketQuery.src,PacketCopy.cell,lo,hi,tree,counter,factor,base,stop,inc,BitVec.add_zero,Nat.add_zero,if_true,if_false]
  all_goals first | rfl | (fin_cases i <;> decide)
#print axioms form
end ShrincsGolfCandidate.Caps2833.KG.HeaderDeep
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Round
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCopy PacketFrame KG.Block
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

structure Ready (s : MachineState) (sk : SecretKey) (i : Nat) : Prop where
  pc : s.pc = if i=258 then 0x1194#64 else 0x114c#64
  input : PacketQuery.Input s sk 3 0 i
  tape : s.getReg .x14=cell i
  stop : s.getReg .x8=cell 258
  bump : s.getReg .x26=4096#64

def Outside (i : Nat) (x : Word) : Prop :=
  x≠src ∧ (∀ k : Fin 4,x≠dst+BitVec.ofNat 64 (8*k.val)) ∧ ∀ k : Fin 4,x≠cellWord i k

abbrev clob : List Reg := [.x5,.x10,.x11,.x12,.x14]

theorem registers (s : MachineState) (a : BitVec 256) : RegsPreserved clob s (endState s a) := by
  intro r hr;cases r <;> first | exact False.elim (hr (by decide)) | rfl

theorem away (s : MachineState) (sk : SecretKey) (i : Nat) (hi : i<258) (a : BitVec 256)
    (ready : Ready s sk i) (x : Word) (ho : Outside i x) : (endState s a).getMem x=s.getMem x := by
  obtain ⟨header,scratch,tape⟩:=ho
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne header,write_ne _ _ _ _ tape]
  let u:=b114c s
  have ds : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [ready.input.ptr];rfl
  change (writeHash u a).getMem x=s.getMem x
  exact writeHash_getMem_ne u a x (ds ▸ scratch 0) (ds ▸ scratch 1) (ds ▸ scratch 2) (ds ▸ scratch 3)

theorem write (s : MachineState) (sk : SecretKey) (i : Nat) (hi : i<258) (a : BitVec 256)
    (ready : Ready s sk i) (k : Fin 4) : (endState s a).getMem (cellWord i k)=dataWord a k := by
  have h : cellWord i k ≠ src := by
    intro e;have j:=congrArg BitVec.toNat e;rw [cell_nat _ hi _] at j;change _=0xdfff28 at j;have:=k.isLt;omega
  rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_ne h,write_at _ _ _ hi]

private theorem bump_tag (i : Nat) :
    BitVec.ofNat 64 (45+256*3+4096*i)+4096#64=BitVec.ofNat 64 (45+256*3+4096*(i+1)) :=by
  change BitVec.ofNat 64 (45+256*3+4096*i)+BitVec.ofNat 64 4096=_
  rw [←BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem nextReady (s : MachineState) (sk : SecretKey) (i : Nat) (hi : i<258) (a : BitVec 256)
    (ready : Ready s sk i) : Ready (endState s a) sk (i+1) := by
  have ctl:=control (b114c s) a i hi ready.tape ready.stop
  have hd : (endState s a).getMem src=BitVec.ofNat 64 (45+256*3+4096*(i+1)) := by
    have tag : s.getMem src=BitVec.ofNat 64 (45+256*3+4096*i) :=ready.input.addr
    rw [memory _ i hi _ ready.input.ptr ready.tape,nextMemory,MachineState.getMem_setMem_eq,tag,ready.bump]
    exact bump_tag i
  have rest (j : Fin 7) : (endState s a).getMem (src+BitVec.ofNat 64 (8*(j.val+1)))=s.getMem (src+BitVec.ofNat 64 (8*(j.val+1))) := by
    apply away _ _ _ hi _ ready
    have ext : (src+BitVec.ofNat 64 (8*(j.val+1))).toNat=0xdfff28+8*(j.val+1) := by have:=j.isLt;simp [src,BitVec.toNat_add];omega
    refine ⟨?_,?_,?_⟩
    · intro e;have t:=congrArg BitVec.toNat e;rw [ext] at t;change _=0xdfff28 at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext] at t;have:=k.isLt;simp [dst,BitVec.toNat_add] at t;omega
    · intro k e;have t:=congrArg BitVec.toNat e;rw [ext,cell_nat _ hi _] at t;have:=k.isLt;omega
  exact ⟨ctl.2,⟨ready.input.ptr,hd,(rest 0).trans ready.input.treeId,(rest 1).trans ready.input.key0,
    (rest 2).trans ready.input.key1,(rest 3).trans ready.input.z0,(rest 4).trans ready.input.z1,
    (rest 5).trans ready.input.z2,(rest 6).trans ready.input.z3⟩,ctl.1,ready.stop,ready.bump⟩

theorem run (s : MachineState) (sk : SecretKey) (i : Nat) (hi : i<258) (r : Ready s sk i) :
    SimRun keygenImage s (Signer.ask (Logical.privateQuery sk 45 3 0 i)) 18
      (fun t a c=>t=endState s a ∧ c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have pc:=r.pc;rw [if_neg (by omega)] at pc
  have h:=PacketQuery.query s pc sk 3 0 i r.input
  apply h.then_steps_var (M:=13)
  rintro t a c ⟨rfl,_,_,_,_,_,_,_,rfl⟩ _
  have ordinary:=PacketCopy.steps (b114c s) a i hi rfl r.input.ptr r.tape
  exact ⟨13,13,_,by decide,ordinary,rfl,rfl⟩

#print axioms run
#print axioms nextReady
end ShrincsGolfCandidate.Caps2833.KG.Round
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.KG.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCopy PacketFrame KG.Block
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

/- Monadic composition follows the benchmark parent F5_2871.Machine.HtSignProof. -/
private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

def cost (n : Nat) : ExecCost := ⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

def Finished (s : MachineState) (sk : SecretKey) (i n : Nat) (t : MachineState)
   (answers : List (BitVec 256)) (c : ExecCost) : Prop :=
  Round.Ready t sk (i+n) ∧ c=cost n ∧ answers.length=n ∧ RegsPreserved Round.clob s t ∧
  (∀ j : Fin n,∀ k : Fin 4,t.getMem (cellWord (i+j) k)=dataWord (answers[j.val]?.getD 0) k) ∧
  (∀ x,(∀ j : Fin n,Round.Outside (i+j) x)→t.getMem x=s.getMem x)

theorem run (sk : SecretKey) (i n : Nat) (room : i+n≤258) (s : MachineState) (ready : Round.Ready s sk i) :
    SimRun keygenImage s (Signer.batch (fun j=>Signer.ask (Logical.privateQuery sk 45 3 0 j)) n i)
      (18*n) (Finished s sk i n) := by
  induction n generalizing i s with
  | zero=>
    apply (SimRun.of_steps_val ([] : List (BitVec 256)) (Steps.refl s)).conseq (by decide)
    rintro t a c ⟨rfl,rfl,rfl⟩ _
    exact ⟨ready,rfl,rfl,RegsPreserved.refl Round.clob _,fun j=>Fin.elim0 j,fun _ _=>rfl⟩
  | succ n ih=>
    have h : i<258 :=by omega
    change SimRun keygenImage s (Signer.ask (Logical.privateQuery sk 45 3 0 i) >>= _) _ _
    rw [show 18*(n+1)=18+18*n by omega]
    apply SimRun.bind_flat (Round.run s sk i h ready)
    rintro t a c ⟨rfl,rfl⟩ _
    have after:=ih (i+1) (by omega) _ (Round.nextReady s sk i h a ready)
    apply (SimRun.bind_pure (fun xs=>a::xs) after).conseq le_rfl
    rintro u bs c ⟨xs,⟨finish,rfl,len,regsEq,body,frame⟩,rfl⟩ _
    refine ⟨by simpa only [Nat.succ_add,Nat.add_succ] using finish,?_,by simp [len],fun r hr=>(regsEq r hr).trans (Round.registers s a r hr),?_,?_⟩
    · simp [cost,ExecCost.add,Nat.mul_succ,Nat.add_comm]
    · intro j k
      refine Fin.cases ?_ (fun m=>?_) j
      · change u.getMem (cellWord i k)=dataWord a k
        rw [frame]
        · exact Round.write s sk i h a ready k
        · intro z
          have jlim : i+1+z.val<258 := by have:=z.isLt;omega
          have ck:=cell_nat i h k
          refine ⟨?_,?_,?_⟩
          · intro e;have nh:=congrArg BitVec.toNat e;rw [ck] at nh;change _=0xdfff28 at nh;have:=k.isLt;omega
          · intro m e;have nh:=congrArg BitVec.toNat e;rw [ck] at nh
            have:=m.isLt;have:=k.isLt;simp [dst,BitVec.toNat_add] at nh;omega
          · intro m e;have eq:=((cell_disjoint i (i+1+z.val) h jlim k m).mp e).1;omega
      · have tail:=body m k
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail
    · intro x outside
      rw [frame]
      · exact Round.away s sk i h a ready x (by simpa using outside 0)
      · intro j;simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using outside j.succ

#print axioms run
end ShrincsGolfCandidate.Caps2833.KG.Batch
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.KG.GroupBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCopy PacketFrame KG.Block
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

/- Monadic composition follows the benchmark parent F5_2871.Machine.HtSignProof. -/
private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

def cost (n : Nat) : ExecCost := ⟨18*n,(17+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

structure Site where
  size : Nat
  bounded : size≤258
  regs : List Reg
  Ready : MachineState→SecretKey→Nat→Nat→Prop
  after : MachineState→BitVec 256→MachineState
  once (s : MachineState) (sk : SecretKey) (origin i : Nat) (room : i<size) (ready : Ready s sk origin i) :
    SimRun keygenImage s (Signer.ask (Logical.privateQuery sk 45 3 0 (origin+i))) 18
      (fun t a c=>t=after s a ∧ c=⟨18,17+ORACLE_QUERY_RISCV_CYCLES,1,1⟩)
  next (s : MachineState) (sk : SecretKey) (origin i : Nat) (room : i<size) (a : BitVec 256)
    (ready : Ready s sk origin i) : Ready (after s a) sk origin (i+1)
  frame (s : MachineState) (a : BitVec 256) : RegsPreserved regs s (after s a)
  write (s : MachineState) (sk : SecretKey) (origin i : Nat) (room : i<size) (a : BitVec 256)
    (ready : Ready s sk origin i) (k : Fin 4) : (after s a).getMem (cellWord i k)=dataWord a k
  away (s : MachineState) (sk : SecretKey) (origin i : Nat) (room : i<size) (a : BitVec 256)
    (ready : Ready s sk origin i) (x : Word) (free : Round.Outside i x) : (after s a).getMem x=s.getMem x

def Finished (site : Site) (s : MachineState) (sk : SecretKey) (origin i n : Nat) (t : MachineState)
   (answers : List (BitVec 256)) (c : ExecCost) : Prop :=
  site.Ready t sk origin (i+n) ∧ c=cost n ∧ answers.length=n ∧ RegsPreserved site.regs s t ∧
  (∀ j : Fin n,∀ k : Fin 4,t.getMem (cellWord (i+j) k)=dataWord (answers[j.val]?.getD 0) k) ∧
  (∀ x,(∀ j : Fin n,Round.Outside (i+j) x)→t.getMem x=s.getMem x)

theorem run (site : Site) (sk : SecretKey) (origin i n : Nat) (room : i+n≤site.size) (s : MachineState) (ready : site.Ready s sk origin i) :
    SimRun keygenImage s (Signer.batch (fun j=>Signer.ask (Logical.privateQuery sk 45 3 0 j)) n (origin+i))
      (18*n) (Finished site s sk origin i n) := by
  induction n generalizing i s with
  | zero=>
    apply (SimRun.of_steps_val ([] : List (BitVec 256)) (Steps.refl s)).conseq (by decide)
    rintro t a c ⟨rfl,rfl,rfl⟩ _
    exact ⟨ready,rfl,rfl,RegsPreserved.refl site.regs _,fun j=>Fin.elim0 j,fun _ _=>rfl⟩
  | succ n ih=>
    have h : i<site.size :=by omega
    have lim:=site.bounded
    change SimRun keygenImage s (Signer.ask (Logical.privateQuery sk 45 3 0 (origin+i)) >>= _) _ _
    rw [show 18*(n+1)=18+18*n by omega]
    apply SimRun.bind_flat (site.once s sk origin i h ready)
    rintro t a c ⟨rfl,rfl⟩ _
    have after:=ih (i+1) (by omega) _ (site.next s sk origin i h a ready)
    apply (SimRun.bind_pure (fun xs=>a::xs) after).conseq le_rfl
    rintro u bs c ⟨xs,⟨finish,rfl,len,regsEq,body,frame⟩,rfl⟩ _
    refine ⟨by simpa only [Nat.succ_add,Nat.add_succ] using finish,?_,by simp [len],fun r hr=>(regsEq r hr).trans (site.frame s a r hr),?_,?_⟩
    · simp [cost,ExecCost.add,Nat.mul_succ,Nat.add_comm]
    · intro j k
      refine Fin.cases ?_ (fun m=>?_) j
      · change u.getMem (cellWord i k)=dataWord a k
        rw [frame]
        · exact site.write s sk origin i h a ready k
        · intro z
          have jlim : i+1+z.val<258 := by have:=z.isLt;omega
          have ck:=cell_nat i (by omega) k
          refine ⟨?_,?_,?_⟩
          · intro e;have nh:=congrArg BitVec.toNat e;rw [ck] at nh;change _=0xdfff28 at nh;have:=k.isLt;omega
          · intro m e;have nh:=congrArg BitVec.toNat e;rw [ck] at nh
            have:=m.isLt;have:=k.isLt;simp [dst,BitVec.toNat_add] at nh;omega
          · intro m e;have eq:=((cell_disjoint i (i+1+z.val) (by omega) jlim k m).mp e).1;omega
      · have tail:=body m k
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail
    · intro x outside
      rw [frame]
      · exact site.away s sk origin i h a ready x (by simpa using outside 0)
      · intro j;simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using outside j.succ

#print axioms run
end ShrincsGolfCandidate.Caps2833.KG.GroupBatch
end
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.DeepPacket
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
end ShrincsGolfCandidate.Caps2833.KG.DeepPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.ShortPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def copy (s : MachineState) (a : BitVec 256) := seg12cc (writeHash s a)
def bump (s : MachineState) (a : BitVec 256) := seg12ec (copy s a)
def post (s : MachineState) (a : BitVec 256) := seg12fc (bump s a)

theorem access (s : MachineState) (i : Nat) (hi : i<258) (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) :
  seg12ccSym.res.obligs s := by
  have p := show 0x160000+32*i+32<2^64 by omega
  simp [Result.obligs,Oblig.all,seg12ccSym.res,Oblig.holds,E.eval,Addr.eval,stack,tape,sp,cell,
    accessValid,rangeValid,MEMORY_BYTES,BitVec.toNat_add,BitVec.toNat_ofNat] <;>
    (repeat' apply And.intro) <;> first | omega | (intro h;have e:=congrArg BitVec.toNat h;simp [BitVec.toNat_add,BitVec.toNat_ofNat] at e;omega)

theorem steps (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<258) (pc : s.pc=0x12c8#64)
    (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) :
  Steps keygenImage (writeHash s a) 13 13 (post s a) := by
  have h1 := seg12cc_steps (writeHash s a) (by rw [writeHash_pc,pc];rfl) (access _ i hi (by simpa using stack) (by simpa using tape))
  have sp' : (copy s a).getReg .x2=sp := (show (copy s a).getReg .x2=s.getReg .x2 from rfl).trans stack
  have h2 := seg12ec_steps (copy s a) rfl (by simp [Result.obligs,Oblig.all,seg12ecSym.res,Oblig.holds,E.eval,Addr.eval,sp',sp] <;> decide)
  exact (h1.trans h2).trans (seg12fc_steps (bump s a) rfl (by trivial))

private theorem copied (u : MachineState) (p : Word) (a : BitVec 256) (stack : u.getReg .x2=sp)
  (raw : u.getReg .x14=p) (m0 : u.getMem dst=a.extractLsb' 0 64) (m1 : u.getMem (dst+8)=a.extractLsb' 64 64)
  (m2 : u.getMem (dst+16)=a.extractLsb' 128 64) (m3 : u.getMem (dst+24)=a.extractLsb' 192 64) :
  ∀ x,(seg12cc u).getMem x=(writes u p a).getMem x := by
  intro x
  simp only [seg12cc,Result.toState_getMem,seg12ccSym.res,memEval,Addr.eval,E.eval,stack,raw,BinOp.eval,BitVec.add_zero]
  change (if x=p then u.getMem dst else if x=p+8 then u.getMem (dst+8) else if x=p+16 then u.getMem (dst+16) else if x=p+24 then u.getMem (dst+24) else u.getMem x)=_
  rw [m0,m1,m2,m3]
  have rd (v : MachineState) (a w x : Word) :
      (v.setMem a w).getMem x = if x=a then w else v.getMem x := by
    by_cases h : x=a
    · subst x;rw [if_pos rfl,MachineState.getMem_setMem_eq]
    · rw [if_neg h,MachineState.getMem_setMem_ne h]
  simp only [writes,rd]

theorem copied_answer (s : MachineState) (a : BitVec 256) (i : Nat) (stack : s.getReg .x2=sp)
    (tape : s.getReg .x14=cell i) (destination : s.getReg .x12=dst) :
  ∀ x,(copy s a).getMem x=(writes (writeHash s a) (cell i) a).getMem x := by
  have m:=writeHash_getMem_words s a;rw [destination] at m
  exact copied _ _ _ ((writeHash_getReg _ _ _).trans stack) ((writeHash_getReg _ _ _).trans tape) m.1 m.2.1 m.2.2.1 m.2.2.2

theorem control (s : MachineState) (a : BitVec 256) (i : Nat) (hi : i<258)
    (tape : s.getReg .x14=cell i) (endPtr : s.getReg .x8=cell 258) :
    (post s a).getReg .x14=cell (i+1) ∧ (post s a).pc=if i+1=258 then 0x1300#64 else 0x12b8#64 := by
  have eq : cell i+32#64=cell (i+1) := by
    apply BitVec.eq_of_toNat_eq; simp [cell,BitVec.toNat_add];omega
  have tp : (post s a).getReg .x14=s.getReg .x14+32#64:=rfl
  refine ⟨tp.trans (tape ▸ eq),?_⟩
  change (if (s.getReg .x14+32#64 != s.getReg .x8) then 0x12b8#64 else 0x1300#64)=_
  rw [tape,endPtr,eq]
  by_cases h : i+1=258
  · simp [h]
  · have ne : cell (i+1) ≠ cell 258 := by
      intro e;have k:=congrArg BitVec.toNat e; simp [cell] at k;omega
    simp [h,ne]


#print axioms copied_answer
#print axioms control
end ShrincsGolfCandidate.Caps2833.KG.ShortPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.ShortPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open KG.Block KG.EndBlock
open PacketCopy (sp src dst cell writes)
set_option autoImplicit false
open PacketFrame (cellWord cell_nat write_ne)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def endState (s : MachineState) (a : BitVec 256) := post (b12b8 s) a
def nextMemory (s : MachineState) (i : Nat) (a : BitVec 256) :=
  (writes (writeHash (b12b8 s) a) (cell i) a).setMem src (s.getMem src+s.getReg .x27)

private theorem separate (i : Nat) (hi : i<258) (k : Fin 4) : src≠cellWord i k := by
  intro e;have h:=congrArg BitVec.toNat e;rw [cell_nat _ (by omega) _] at h
  change 0xdfff28=_ at h
  have:=k.isLt;omega

theorem memory (s : MachineState) (i : Nat) (hi : i<258) (ans : BitVec 256)
  (stack : s.getReg .x2=sp) (tape : s.getReg .x14=cell i) : 
  ∀ x,(endState s ans).getMem x=(nextMemory s i ans).getMem x := by
  let u:=b12b8 s
  have d : u.getReg .x12=dst := by change s.getReg .x2+40=dst;rw [stack];rfl
  have copied:=copied_answer u ans i stack tape d
  have head : (copy u ans).getMem src=s.getMem src := by
    rw [copied,write_ne _ _ _ _ (separate i hi)]
    exact writeHash_getMem_ne u ans src (by rw [d];decide) (by rw [d];decide) (by rw [d];decide) (by rw [d];decide)
  have ptr : (copy u ans).getReg .x2=sp := (show (copy u ans).getReg .x2=s.getReg .x2 from rfl).trans stack
  intro x
  change (if x=(copy u ans).getReg .x2+72#64 then
    (copy u ans).getMem ((copy u ans).getReg .x2+72#64)+(copy u ans).getReg .x27 else (copy u ans).getMem x)=_
  rw [ptr,show sp+72#64=src from rfl,head]
  by_cases hx : x=src
  · subst x;rw [if_pos rfl];exact (MachineState.getMem_setMem_eq ..).symm
  · rw [if_neg hx,nextMemory,MachineState.getMem_setMem_ne hx,copied]


#print axioms memory
end ShrincsGolfCandidate.Caps2833.KG.ShortPacket
end
