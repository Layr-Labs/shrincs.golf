import ShrincsGolfCandidate.Caps2833.Signer.Caller.Interface
import ShrincsGolfCandidate.Caps2833.Signer.DigestInput
import ShrincsGolfCandidate.Caps2833.Signer.GrindIngress
import ShrincsGolfCandidate.Caps2833.Signer.TreeReturn

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
abbrev first (p : Logical.Position) (k : Fin 4) := Heap.firstSlot (route p) k
abbrev block (p : Logical.Position) (k : Fin 4) := (params (route p) k.val).block
abbrev limit (p : Logical.Position) (k : Fin 4) := GrindSetup.fuel (route p) k
abbrev counterAddr (k : Fin 4) : Word := word (0x11be0+8*k.val)
abbrev dest (j : Nat) : Word := word (0x11c00+24*j)
abbrev accepted (p : Logical.Position) (k : Fin 4) (c old : Nat) := c<limit p k ∧ old+c/block p k≤182
def written (p : Logical.Position) (k : Fin 4) (a : Word) : Prop :=
  a=counterAddr k ∨ a∈[slot 192,slot 184,slot 176,slot 168] ∨
    ∃j,j<height p k-1 ∧ ∃i:Fin 3,a=dest (first p k-k.val+j)+word (8*i.val)
def stored (s : MachineState) (p : Logical.Position) (k : Fin 4) (outer : List Nat) : Prop :=
  ∀j:Fin outer.length,let a:=dest (first p k-k.val+j.val)
                      (s.getMem a,s.getMem (a+8),s.getMem (a+16))=Heap.merkleValue outer[j.val]
structure Input (s : MachineState) (sk : SecretKey) (p : Logical.Position) (k : Fin 4)
    (c old a : Nat) (outer : List Nat) (root : Dig) : Prop where
  pc : s.pc=0x1d88#64
  stack : s.getReg .x2=sp
  ctr : s.getReg .x27=word c
  divisor : s.getReg .x9=word (block p k)
  layer : s.getReg .x20=word k.val
  negLayer : s.getReg .x19=0#64-word k.val
  tweak : s.getReg .x18=word (36+256*k.val)
  atFirst : s.getReg .x23=word (first p k)
  fuel : s.getMem (slot 8)=word (limit p k)
  oldAt : s.getMem (slot 128)=word old
  heightAt : s.getMem (slot 112)=word (height p k)
  parentAt : s.getMem (slot 96)=word (HtRoute.parent p k)
  remainAt : s.getMem (slot 104)=word (HtRoute.remaining p k)
  hh : s.getMem (slot 64)=hhBase (route p)
  maskAt : s.getMem (slot 72)=mask p
  routeAt : s.getMem (slot 80)=routeWord p
  tables : Boot.Tables s p
  secret : readBuffer s 0 32=sk
  rom : rodata s
  bounded : c≤limit p k
  paid : old≤182
  count : outer.length+1=height p k
  rootAt : TreeHash.rawAt s TreeHash.rootBuffer root
  auth : Heap.material s (first p k) (a::outer)
structure Success (s t : MachineState) (sk : SecretKey) (p : Logical.Position) (k : Fin 4)
    (c old : Nat) (outer : List Nat) (root : Dig) : Prop where
  pc : t.pc=if k.val=3 then 0x1e10#64 else 0x1a58#64
  next (h:k.val+1<4) : Caller.Input t sk p ⟨k.val+1,h⟩
  stack : t.getReg .x2=sp
  tables : Boot.Tables t p
  paid : t.getReg .x15=word (old+c/block p k)
  tweak : t.getReg .x18=word (36+256*(k.val+1))
  negLayer : t.getReg .x19=0#64-word (k.val+1)
  layer : t.getReg .x20=word (k.val+1)
  child : GrindSetup.Message t root
  counter : t.getMem (counterAddr k)=word c
  outerAt : stored t p k outer
  frame (x : Word) (away : ¬written p k x) : t.getMem x=s.getMem x
  regs (r : Reg) (hr : r∈[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x17,.x21,.x22,.x24,.x25,.x26,.x28,.x29,.x30]) : t.getReg r=s.getReg r
def Run := ∀(s : MachineState) (sk : SecretKey) (p : Logical.Position) (k : Fin 4)
  (c old a : Nat) (outer : List Nat) (root : Dig), Input s sk p k c old a outer root →
  ∃n fee t, Steps signImage s n fee t ∧ n≤204 ∧ fee≤261 ∧
   (if accepted p k c old then Success s t sk p k c old outer root
    else t.pc=0x1e08#64 ∧ t.getReg .x2=sp ∧ ∀x,t.getMem x=s.getMem x)
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
def commitWords : List (BitVec 32) := [0x20d9d93#32,0x20dd513#32,0x3a1593#32,0x16585b3#32,0xbea5b023#32,0x8813503#32,0x9013583#32,0x9813603#32,0xa013683#32,0xca13023#32,0xab13c23#32,0xac13823#32,0xad13423#32,0x1a0a13#32,0x10090913#32,0xfff98993#32,0x6813803#32,0x6013683#32,0x400513#32,0x3aaa0e63#32]
theorem actual : CodeAt signImage 0x1a08#64 commitWords := Code.codeAt 642 _ (by decide) (by decide +kernel)
shrincs_block commitSym := symRun {noAlias:=true} commitWords 0x1a08#64 21
abbrev commit (s : MachineState) := commitSym.res.toState s
abbrev commitTouched : List Reg := [.x10,.x11,.x12,.x13,.x16,.x18,.x19,.x20,.x27]
theorem commit_regs (s : MachineState) : RegsPreserved commitTouched s (commit s) :=
   SymState.regsPreserved (by decide) s _
structure CommitInput (s : MachineState) (p : Logical.Position) (k : Fin 4) (c : Nat) (root : Dig) : Prop where
  pc : s.pc=0x1a08#64
  stack : s.getReg .x2=sp
  layer : s.getReg .x20=word k.val
  bin : s.getReg .x22=0x12000#64
  ctr : s.getReg .x27=word c
  bounded : c<2^32
  neg : s.getReg .x19=0#64-word k.val
  tweak : s.getReg .x18=word (36+256*k.val)
  remainAt : s.getMem (slot 104)=word (HtRoute.remaining p k)
  parentAt : s.getMem (slot 96)=word (HtRoute.parent p k)
  raw : TreeHash.rawAt s TreeHash.rootBuffer root
theorem commit_step (s : MachineState) (p : Logical.Position) (k : Fin 4) (c : Nat) (root : Dig)
    (h : CommitInput s p k c root) : Steps signImage s 20 20 (commit s) := by
  apply symRun_sound commitSym actual s h.pc
  simp only [Result.obligs,commitSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h.stack,h.layer,h.bin]
  fin_cases k <;> decide +kernel
theorem commit_frame (s : MachineState) (p : Logical.Position) (k : Fin 4) (c : Nat) (root : Dig)
    (h : CommitInput s p k c root) (x : Word) (away : x∉[counterAddr k,slot 192,slot 184,slot 176,slot 168]) :
    (commit s).getMem x=s.getMem x := by
  change memEval s commitSym.res.st.mem x=_
  apply memEval_eq_of_ne;intro e he
  simp only [commitSym.res,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> (intro eq;apply away;subst x;simp [Addr.eval,E.eval,BinOp.eval,h.stack,h.layer,h.bin,slot,sp,word,counterAddr] <;> fin_cases k <;> decide)
theorem commit_registers (s : MachineState) (p : Logical.Position) (k : Fin 4) (c : Nat) (root : Dig)
    (h : CommitInput s p k c root) :
    (commit s).pc=(if k.val=3 then 0x1e10#64 else 0x1a58#64) ∧ (commit s).getReg .x20=word (k.val+1) ∧
    (commit s).getReg .x18=word (36+256*(k.val+1)) ∧ (commit s).getReg .x19=0#64-word (k.val+1) ∧
    (commit s).getReg .x16=word (HtRoute.remaining p k) ∧ (commit s).getReg .x13=word (HtRoute.parent p k) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (if (s.getReg .x20+1#64 == 4#64) then _ else _)=_;rw [h.layer];fin_cases k <;> rfl
  · change s.getReg .x20+1#64=_;rw [h.layer];fin_cases k <;> rfl
  · change s.getReg .x18+256#64=_;rw [h.tweak];fin_cases k <;> rfl
  · change s.getReg .x19+0xffffffffffffffff#64=_;rw [h.neg];fin_cases k <;> rfl
  · change s.getMem (s.getReg .x2+104#64)=_;rw [h.stack];exact h.remainAt
  · change s.getMem (s.getReg .x2+96#64)=_;rw [h.stack];exact h.parentAt
theorem commit_data (s : MachineState) (p : Logical.Position) (k : Fin 4) (c : Nat) (root : Dig)
    (h : CommitInput s p k c root) :
    GrindSetup.Message (commit s) root ∧ (commit s).getMem (counterAddr k)=word c := by
  have zx : ((word c<<<32)>>>32)=word c := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide)]
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have z:=h.bounded;omega : c<2^64),Nat.mod_eq_of_lt h.bounded]
  have C:=h.ctr
  obtain ⟨A,B,D,F⟩:=h.raw
  constructor
  · constructor <;> (simp only [commit,Result.toState_getMem,commitSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,h.layer,h.bin];fin_cases k <;> first | exact A | exact B | exact D | exact F)
  · simp only [commit,Result.toState_getMem,commitSym.res,memEval,Addr.eval,E.eval,BinOp.eval,h.stack,h.layer,h.bin,C,zx]
    fin_cases k <;> exact zx
#print axioms commit_step
#print axioms commit_data
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
abbrev charged (s : MachineState) := b1d9c (b1d88 s)
abbrev ready (s : MachineState) := b1db4 (b1dac (charged s))
abbrev entryTouched : List Reg := [.x1,.x10,.x11,.x15,.x31]
theorem entry_regs (s : MachineState) : RegsPreserved entryTouched s (ready s) := by
  intro r hr
  have K {v : MachineState} : RegsPreserved entryTouched v (b1d88 v) := SymState.regsPreserved (by decide) _ _
  have J {v : MachineState} : RegsPreserved entryTouched v (b1d9c v) := SymState.regsPreserved (by decide) _ _
  have I {v : MachineState} : RegsPreserved entryTouched v (b1dac v) := SymState.regsPreserved (by decide) _ _
  have H {v : MachineState} : RegsPreserved entryTouched v (b1db4 v) := SymState.regsPreserved (by decide) _ _
  exact (H r hr).trans ((I r hr).trans ((J r hr).trans (K r hr)))
theorem entry_mem (s : MachineState) (x : Word) : (ready s).getMem x=s.getMem x := rfl
theorem finite_parameters (r : Bool) (k : Fin 4) :
    0<(params r k.val).block ∧ (params r k.val).block<2^32 ∧ GrindSetup.fuel r k<2^32 ∧
    2≤(params r k.val).height ∧ (params r k.val).height≤10 ∧ k.val≤Heap.firstSlot r k ∧
    Heap.firstSlot r k-k.val+((params r k.val).height-1)≤34 := by decide +revert +kernel
theorem header (s : MachineState) (k : Fin 4) (p : Logical.Position) (old c : Nat)
    (pc : s.pc=0x1d88#64) (stk : s.getReg .x2=sp) (ctr : s.getReg .x27=word c)
    (dv : s.getReg .x9=word (block p k)) (oldAt : s.getMem (slot 128)=word old)
    (hh : s.getMem (slot 112)=word (height p k)) (cap : s.getMem (slot 8)=word (limit p k))
    (cb : c≤limit p k) (ob : old≤182) :
    if accepted p k c old then Steps signImage s 12 15 (ready s) ∧ (ready s).pc=0x1db8#64 ∧
      (ready s).getReg .x10=word (height p k-1) ∧ (ready s).getReg .x15=word (old+c/block p k)
    else ∃n fee t,Steps signImage s n fee t ∧ n≤9 ∧ fee≤12 ∧ t.pc=0x1e08#64 ∧ t.getReg .x2=sp ∧ ∀x,t.getMem x=s.getMem x := by
  obtain ⟨positive,bsmall,lsmall,hge,hle,_,_⟩:=finite_parameters (route p) k
  change limit p k<2^32 at lsmall
  have small : c<2^32 := by omega
  have lim : s.getMem (s.getReg .x2+8#64)=word (limit p k) := by rw [stk];exact cap
  have step:=b1d88_steps s pc (by simp only [Result.obligs,b1d88Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,stk];decide)
  have out : (b1d88 s).pc=if c=limit p k then 0x1e08#64 else 0x1d9c#64 := by
    change (if (s.getReg .x27 == s.getMem (s.getReg .x2+8#64)) then _ else _)=_
    rw [ctr,lim]
    by_cases h:c=limit p k
    · simp [h,E.eval]
    · have n : word c≠word (limit p k) := by
        intro e;have j:=congrArg BitVec.toNat e
        simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : c<2^64),Nat.mod_eq_of_lt (by omega : limit p k<2^64)] at j
        exact h j
      simp [n,h,E.eval]
  by_cases hit:c=limit p k
  · rw [if_neg (show ¬accepted p k c old from fun h=>(Nat.ne_of_lt h.1) hit)]
    rw [if_pos hit] at out
    exact ⟨5,5,_,step,by decide,by decide,out,stk,fun _=>rfl⟩
  have good:c<limit p k:=by omega
  have quotient : c/block p k<183 := (Nat.div_lt_iff_lt_mul positive).2 good
  have oldWord : (b1d88 s).getReg .x15=word old := by change s.getMem (s.getReg .x2+128#64)=_;rw [stk];exact oldAt
  obtain ⟨st,ch,branch⟩:=GrindBudget.charge (b1d88 s) (out.trans (if_neg hit)) c (block p k) old ctr dv oldWord small bsmall positive quotient ob
  by_cases room:old+c/block p k≤182
  · rw [if_pos (show accepted p k c old from ⟨good,room⟩)]
    have d:Steps signImage (charged s) 2 2 (b1dac (charged s)):=b1dac_steps _ (branch.trans (if_neg (by omega))) (by trivial)
    have hword:(charged s).getReg .x11=word (height p k):=by change s.getMem (s.getReg .x2+112#64)=_;rw [stk];exact hh
    have H (r:Bool) (k:Fin 4) : (word (params r k.val).height).ult 2#64=false ∧
        word (params r k.val).height+0xffffffffffffffff#64=word ((params r k.val).height-1) := by decide +revert +kernel
    have sub:=H (route p) k
    have e:(b1dac (charged s)).pc=0x1db4#64:=by change (if ((charged s).getReg .x11).ult 2#64 then _ else _)=_;rw [hword,sub.1];rfl
    refine ⟨((step.trans st).trans d).trans (b1db4_steps _ e (by trivial)),rfl,?_,ch⟩
    change (charged s).getReg .x11+0xffffffffffffffff#64=_
    rw [hword];exact sub.2
  · rw [if_neg (show ¬accepted p k c old from fun h=>room h.2)]
    exact ⟨9,12,_,step.trans st,by decide,by decide,branch.trans (if_pos (by omega)),stk,fun _=>rfl⟩
#print axioms header
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev rowTouched : List Reg := [.x10,.x11,.x12,.x13,.x14,.x23]
abbrev row (s : MachineState) := b1de8 (b1db8 s)
abbrev fieldsAt (s : MachineState) (a : Word) := (s.getMem a,s.getMem (a+8),s.getMem (a+16))
abbrev copyIndex (z : Word) := (z<<<32)>>>32
abbrev fromReg (s : MachineState) := copyIndex (s.getReg .x23+1) * s.getReg .x26 + s.getReg .x8
abbrev dstReg (s : MachineState) := copyIndex (s.getReg .x19+s.getReg .x23) * s.getReg .x26 +
      (wordResult .add ((s.getReg .x22).truncate 32) 0xfffffc00#32).signExtend 64
theorem row_regs (s : MachineState) : RegsPreserved rowTouched s (row s) := by
  intro r hr
  have K {v : MachineState} : RegsPreserved rowTouched v (b1db8 v) := SymState.regsPreserved (by decide) _ _
  have J {v : MachineState} : RegsPreserved rowTouched v (b1de8 v) := SymState.regsPreserved (by decide) _ _
  exact (J r hr).trans (K r hr)
theorem pair (s : MachineState) (k : Fin 4) (j : Fin 38) (le : k.val≤j.val)
    (src : s.getReg .x8=0x11810#64) (str : s.getReg .x26=24#64) (d : s.getReg .x22=0x12000#64)
    (i : s.getReg .x23=word j.val) (neg : s.getReg .x19=0#64-word k.val) :
    fromReg s=Heap.output (j.val+1) ∧ dstReg s=dest (j.val-k.val) := by
  simp only [fromReg,dstReg,src,str,d,i,neg]
  have F : ∀j:Fin 38,copyIndex (word j.val+1)*24+0x11810=Heap.output (j.val+1) := by decide +kernel
  have D : ∀k:Fin 4,∀j:Fin 38,k.val≤j.val→copyIndex (0#64-word k.val+word j.val)*24+0x11c00=dest (j.val-k.val) := by decide +kernel
  exact ⟨F j,D k j le⟩
theorem row_access (a b : Fin 38) (i : Fin 3) :
    accessValid (Heap.output a.val+word (8*i.val)) 8=true ∧ accessValid (dest b.val+word (8*i.val)) 8=true := by
  constructor
  · have H : ∀a:Fin 38,∀i:Fin 3,accessValid (Heap.output a.val+word (8*i.val)) 8=true := by decide +kernel
    exact H a i
  · have H : ∀b:Fin 38,∀i:Fin 3,accessValid (dest b.val+word (8*i.val)) 8=true := by decide +kernel
    exact H b i
theorem apart (a b : Fin 38) (i j : Fin 3) :
    Heap.output a.val+word (8*i.val)≠dest b.val+word (8*j.val) := by
  have A:=a.isLt;have B:=b.isLt;have I:=i.isLt;have J:=j.isLt
  intro h;have eq:=congrArg BitVec.toNat h
  simp only [Heap.output,dest,word,←BitVec.ofNat_add,BitVec.toNat_ofNat] at eq
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  omega
theorem branch (s : MachineState) (n : Fin 10) (counter:s.getReg .x10=word n.val) :
   (b1de8 s).pc=(if n.val=1 then 0x1e04#64 else 0x1db8#64) := by
  simp only [b1de8,Result.toState_pc,b1de8Sym.res,E.eval,BinOp.eval,CmpOp.eval,counter]
  fin_cases n <;> rfl
theorem copy_row (s : MachineState) (k : Fin 4) (j : Nat) (left : Fin 10)
    (pos : 0<left.val) (bound : j+1<38) (ge : k.val≤j) (pc : s.pc=0x1db8#64)
    (src : s.getReg .x8=0x11810#64) (str : s.getReg .x26=24#64) (dbase : s.getReg .x22=0x12000#64)
    (idx : s.getReg .x23=word j) (neg : s.getReg .x19=0#64-word k.val) (cnt : s.getReg .x10=word left.val) :
    let a:=Heap.output (j+1)
    let b:=dest (j-k.val)
    Steps signImage s 19 25 (row s) ∧ (row s).pc=(if left.val=1 then 0x1e04#64 else 0x1db8#64) ∧
     (row s).getReg .x23=word (j+1) ∧ (row s).getReg .x10=word (left.val-1) ∧
     fieldsAt (row s) b=fieldsAt s a ∧
      ∀x,(∀i:Fin 3,x≠b+word (8*i.val))→(row s).getMem x=s.getMem x := by
  let a:=Heap.output (j+1);let b:=dest (j-k.val)
  obtain ⟨sf,df⟩:=pair s k ⟨j,by omega⟩ ge src str dbase idx neg
  change fromReg s=a at sf;change dstReg s=b at df
  have access (i : Fin 3):accessValid (a+word (8*i.val)) 8=true ∧ accessValid (b+word (8*i.val)) 8=true :=
    row_access ⟨j+1,bound⟩ ⟨j-k.val,by omega⟩ i
  have split (i z : Fin 3):a+word (8*i.val)≠b+word (8*z.val):=apart ⟨j+1,bound⟩ ⟨j-k.val,by omega⟩ i z
  have a0:accessValid a 8=true:=by simpa using (access 0).1
  have a8:accessValid (a+8) 8=true:=(access 1).1
  have a16:accessValid (a+16) 8=true:=(access 2).1
  have b0:accessValid b 8=true:=by simpa using (access 0).2
  have b8:accessValid (b+8) 8=true:=(access 1).2
  have b16:accessValid (b+16) 8=true:=(access 2).2
  have first:=b1db8_steps s pc (by simp only [Result.obligs,b1db8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval];change accessValid (fromReg s+16#64) 8=true; rw [sf];exact a16)
  let t:=b1db8 s
  have sa:t.getReg .x12=a:=sf
  have de:t.getReg .x11=b:=by simp only [t,b1db8,Result.toState_getReg,b1db8Sym.res,RegFile.get,E.eval,BinOp.eval,Addr.eval]; exact df
  have hv:t.getReg .x13=s.getMem (a+16):=by change s.getMem (fromReg s+16)=_;rw [sf]
  have e08:a≠b+8:=by simpa using split 0 1
  have e016:a≠b+16:=by simpa using split 0 2
  have e816:a+8#64≠b+16#64:=split 1 2
  have second:=b1de8_steps t rfl (by simp [Result.obligs,b1de8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sa,de,a0,a8,b0,b8,b16,e08,e016,e816] <;> exact ⟨e016,e08,b8,a8,b16⟩)
  have mem(x:Word) : (row s).getMem x=if x=b then s.getMem a else if x=b+8 then s.getMem (a+8) else if x=b+16 then s.getMem (a+16) else s.getMem x := by
    change (b1de8 t).getMem x=_
    simp only [b1de8,Result.toState_getMem,b1de8Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,sa,de,hv]
    rfl
  have ar(n:Fin 10)(h:0<n.val):word n.val+0xffffffffffffffff#64=word (n.val-1) ∧
      ((word n.val+0xffffffffffffffff#64 != 0#64)=decide (n.val≠1)) := by decide +revert +kernel
  obtain ⟨sub,br⟩:=ar left pos
  have diff (x:Word) : x+8≠x ∧ x+16≠x ∧ x+16≠x+8 := by bv_omega
  obtain ⟨d8,d16,d168⟩:=diff b
  refine ⟨first.trans second,?_,?_,?_,?_,?_⟩
  · exact branch t left (show t.getReg .x10=word left.val from cnt)
  · change s.getReg .x23+1#64=word (j+1);rw [idx];exact (BitVec.ofNat_add _ _).symm
  · change s.getReg .x10+0xffffffffffffffff#64=_;rw [cnt];exact sub
  · change fieldsAt (row s) b=fieldsAt s a
    unfold fieldsAt; simp only [mem,if_pos rfl,if_neg d8,if_neg d16,if_neg d168,if_true]
  · intro x non
    have n0:x≠b:=by simpa using non 0
    rw [mem,if_neg n0,if_neg (show x≠b+8 from non 1),if_neg (show x≠b+16 from non 2)]
#print axioms copy_row
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
def walk (s:MachineState) : Nat → MachineState
 | 0 => s
 | n+1 => walk (row s) n
theorem walk_regs (s:MachineState) (n:Nat) : RegsPreserved rowTouched s (walk s n) := by
  induction n generalizing s with
  | zero=>intro r hr;rfl
  | succ n ih=>intro r hr;exact (ih (row s) r hr).trans (row_regs s r hr)
theorem dest_unique (i j : Nat) (a b : Fin 3) (ib : i<38) (jb:j<38)
    (h : dest i+word (8*a.val)=dest j+word (8*b.val)) : i=j := by
  have B:=b.isLt;have A:=a.isLt;have e:=congrArg BitVec.toNat h
  simp only [dest,word,←BitVec.ofNat_add,BitVec.toNat_ofNat] at e
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at e;omega
private theorem fields_congr {s t : MachineState} (a : Word) (h:∀b:Fin 3,t.getMem (a+word (8*b.val))=s.getMem (a+word (8*b.val))) :
    fieldsAt t a=fieldsAt s a := Prod.ext (by simpa using h 0) (Prod.ext (h 1) (h 2))
theorem copy_rows (s:MachineState) (k:Fin 4) (j n:Nat)
    (pc:s.pc=(if n=0 then 0x1e04#64 else 0x1db8#64)) (src:s.getReg .x8=0x11810#64)
    (str:s.getReg .x26=24#64) (db:s.getReg .x22=0x12000#64) (ix:s.getReg .x23=word j)
    (neg:s.getReg .x19=0#64-word k.val) (count:s.getReg .x10=word n) (room:j+n<38) (ge:k.val≤j) (sm:n<10) :
    Steps signImage s (19*n) (25*n) (walk s n) ∧ (walk s n).pc=0x1e04#64 ∧
    (∀u,u<n → fieldsAt (walk s n) (dest (j-k.val+u))=fieldsAt s (Heap.output (j+1+u))) ∧
    ∀x,(∀u,u<n→∀b:Fin 3,x≠dest (j-k.val+u)+word (8*b.val)) → (walk s n).getMem x=s.getMem x := by
  induction n generalizing s j with
  | zero=> exact ⟨Steps.refl _,by simpa [walk] using pc,fun u hu=>False.elim ((Nat.not_lt_zero _) hu),fun _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨one,p1,ix1,n1,three,frame⟩:=copy_row s k j ⟨n+1,sm⟩ (Nat.zero_lt_succ n) (by omega) ge (by simpa using pc) src str db ix neg count
    have rr:=row_regs s
    obtain ⟨tail,last,values,keep⟩:=ih (row s) (j+1) (by simpa only [Nat.succ.injEq] using p1)
       ((rr _ (by decide)).trans src) ((rr _ (by decide)).trans str) ((rr _ (by decide)).trans db) ix1
       ((rr _ (by decide)).trans neg) n1 (by omega) (by omega) (by omega)
    have hsub:j+1-k.val=j-k.val+1:=by omega
    refine ⟨by simpa only [walk,Nat.mul_succ,Nat.add_comm] using one.trans tail,last,?_,?_⟩
    · intro u hu
      cases u with
      | zero=>
        have stay (b:Fin 3) : (walk (row s) n).getMem (dest (j-k.val)+word (8*b.val))=(row s).getMem (dest (j-k.val)+word (8*b.val)) := by
          apply keep _;intro z hz d eq
          have e:=dest_unique _ _ _ _ (by omega) (by omega) eq;omega
        simpa only [walk,Nat.add_zero] using (fields_congr _ stay).trans three
      | succ u=>
        have stay (b:Fin 3) : (row s).getMem (Heap.output (j+1+1+u)+word (8*b.val))=s.getMem (Heap.output (j+1+1+u)+word (8*b.val)) := by
          apply frame _;intro d;exact apart ⟨j+1+1+u,by omega⟩ ⟨j-k.val,by omega⟩ b d
        simpa only [walk,hsub,show j-k.val+1+u=j-k.val+(u+1) by omega,show j+1+1+u=j+1+(u+1) by omega] using (values u (by omega)).trans (fields_congr _ stay)
    · intro x outside
      apply (keep x ?_).trans (frame x (by simpa only [Nat.add_zero] using outside 0 (by omega)))
      intro u hu b;simpa only [hsub,show j-k.val+1+u=j-k.val+(u+1) by omega] using outside (u+1) (by omega) b
theorem content {s:MachineState} (j:Nat) (xs:List Nat) (m:Heap.material s j xs) (i:Fin xs.length) :
    fieldsAt s (Heap.output (j+i.val))=Heap.merkleValue xs[i.val] := by
  induction xs generalizing j with
  | nil=>exact Fin.elim0 i
  | cons x xs ih=>
    rcases i with ⟨i,hi⟩;cases i with
    | zero=>simpa only [Nat.add_zero,List.getElem_cons_zero] using m.1
    | succ n=>
      have z:=ih (j+1) m.2 ⟨n,by simp at hi;omega⟩
      simpa only [List.getElem_cons_succ,show j+(n+1)=j+1+n by omega] using z
#print axioms copy_rows
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
abbrev copies (p : Logical.Position) (k : Fin 4) (x : Word) : Prop :=
  ∃j,j<height p k-1 ∧ ∃i:Fin 3,x=dest (first p k-k.val+j)+word (8*i.val)
abbrev body (s:MachineState) (p:Logical.Position) (k:Fin 4) := b1e04 (walk (ready s) (height p k-1))
abbrev bodyTouched : List Reg := [.x1,.x10,.x11,.x12,.x13,.x14,.x15,.x23,.x31]
theorem body_regs (s:MachineState) (p:Logical.Position) (k:Fin 4) : RegsPreserved bodyTouched s (body s p k) := by
  intro r hr
  have E:r∉entryTouched:=by cases r <;>simp_all [entryTouched,bodyTouched]
  have R:r∉rowTouched:=by cases r <;>simp_all [rowTouched,bodyTouched]
  have J {v : MachineState} : RegsPreserved [] v (b1e04 v):=SymState.regsPreserved (by decide) _ _
  exact (J r (by simp)).trans ((walk_regs _ _ r R).trans (entry_regs _ r E))
theorem body_run (s:MachineState) (sk:SecretKey) (p:Logical.Position) (k:Fin 4) (c old a:Nat) (outer:List Nat) (root:Dig)
    (h : Input s sk p k c old a outer root) (ok:accepted p k c old) :
    let n:=height p k-1
    Steps signImage s (13+19*n) (16+25*n) (body s p k) ∧ (body s p k).pc=0x1a08#64 ∧
    (body s p k).getReg .x15=word (old+c/block p k) ∧ stored (body s p k) p k outer ∧
    ∀x,¬copies p k x → (body s p k).getMem x=s.getMem x := by
  obtain ⟨step,pc,cnt,paid⟩:=if_pos ok ▸ header s k p old c h.pc h.stack h.ctr h.divisor h.oldAt h.heightAt h.fuel h.bounded h.paid
  obtain ⟨_,_,_,lo,hi,ge,_⟩:=finite_parameters (route p) k
  change 2≤height p k at lo;change height p k≤10 at hi
  have room: first p k+height p k≤38 := (Heap.room (route p) k).1
  let n:=height p k-1
  have pos : 0<n:=by dsimp[n];omega
  have R:=entry_regs s
  obtain ⟨loop,last,values,keep⟩:=copy_rows (ready s) k (first p k) n (by rw [if_neg (by omega)];exact pc)
    ((R _ (by decide)).trans h.tables.packedDest) ((R _ (by decide)).trans h.tables.stride) ((R _ (by decide)).trans h.tables.bin)
    ((R _ (by decide)).trans h.atFirst) ((R _ (by decide)).trans h.negLayer) cnt (by dsimp [n];omega) ge (by dsimp [n];omega)
  have exit:=b1e04_steps _ last (by trivial)
  have st:= (step.trans loop).trans exit
  refine ⟨by simpa only [n,show 12+19*n+1=13+19*n by omega,show 15+25*n+1=16+25*n by omega] using st,rfl,?_,?_,?_⟩
  · exact (walk_regs _ _ .x15 (by decide)).trans paid
  · intro j
    have le:j.val<n:=by have J:=j.isLt;have C:=h.count;dsimp [n];omega
    exact (values j.val le).trans (content (first p k+1) outer h.auth.2 j)
  · intro x non
    apply (keep x ?_).trans (entry_mem s x)
    intro u hu b eq;exact non ⟨u,hu,b,eq⟩
theorem copy_addr (p:Logical.Position) (k:Fin 4) (a:Word) (h:copies p k a) :
   0x11c00≤a.toNat ∧ a.toNat<0x11f30 := by
  obtain ⟨j,hj,b,rfl⟩:=h
  have high:= (finite_parameters (route p) k).2.2.2.2.2.2
  change first p k-k.val+(height p k-1)≤34 at high
  have bi:=b.isLt
  simp only [dest,word,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)];omega
#print axioms body_run
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
private theorem written_range (p:Logical.Position) (k:Fin 4) (x:Word) (h:written p k x) :
    (0x11be0≤x.toNat ∧ x.toNat<0x11f30) ∨ (0xdfff18≤x.toNat ∧ x.toNat≤0xdfff30) := by
  rcases h with rfl|stack|rows
  · left;fin_cases k <;> decide +kernel
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stack
    rcases stack with rfl|rfl|rfl|rfl <;>right <;> decide +kernel
  · left;obtain ⟨lo,hi⟩:=copy_addr p k x rows;exact ⟨by omega,hi⟩
private theorem preserved_tables {s t : MachineState} {p : Logical.Position}
    (h:Boot.Tables s p) (stk:∀i:Fin 17,t.getMem (slot (8*i.val))=s.getMem (slot (8*i.val)))
    (regs:∀r:Reg,r∈[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x17,.x21,.x22,.x24,.x25,.x26,.x28,.x29,.x30]→t.getReg r=s.getReg r) : Boot.Tables t p :=
  ⟨(stk 11).trans h.savedMask,(stk 7).trans h.baseHeight,(stk 6).trans h.baseDivisor,(regs _ (by decide)).trans h.packedDest,
   (regs _ (by decide)).trans h.stride,(stk 5).trans h.highBase,(stk 4).trans h.boundsBase,(stk 2).trans h.countBase,
   (stk 3).trans h.row,(stk 0).trans h.routeOffset,(regs _ (by decide)).trans h.bin,(regs _ (by decide)).trans h.rbase,(regs _ (by decide)).trans h.rsecond⟩
private theorem next_layout (p:Logical.Position) (k:Fin 4) (next:k.val+1<4) :
    HtRoute.parent p k=loc p ⟨k.val+1,next⟩ ∧ HtRoute.remaining p k=before p ⟨k.val+1,next⟩ := by
  constructor
  · exact HtRoute.next_stage p ⟨k.val,by omega⟩
  · cases e:route p <;> fin_cases k <;> first | contradiction | (simp [before,HtRoute.remaining,HtRoute.consumed,params,e] at *)
theorem run : Run := by
  intro s sk p k c old a outer root h
  by_cases ok:accepted p k c old
  · let u:=body s p k
    let t:=commit u
    let n:=height p k-1
    obtain ⟨st,pc,paid,outerWords,mem⟩:=body_run s sk p k c old a outer root h ok
    have R : RegsPreserved bodyTouched s u :=body_regs s p k
    have sm:limit p k<2^32 := (finite_parameters (route p) k).2.2.1
    have fixed(i:Fin 26) : u.getMem (slot (8*i.val))=s.getMem (slot (8*i.val)) := by
      apply mem;intro hits;have z:=(copy_addr p k _ hits).2
      have low:0x11f30≤(slot (8*i.val)).toNat:=by fin_cases i <;> decide +kernel
      omega
    obtain ⟨c0,c1,c2,c3⟩:=h.rootAt
    have ci:CommitInput u p k c root := ⟨pc,(R _ (by decide)).trans h.stack,(R _ (by decide)).trans h.layer,
      (R _ (by decide)).trans h.tables.bin,(R _ (by decide)).trans h.ctr,lt_of_le_of_lt h.bounded sm,(R _ (by decide)).trans h.negLayer,
      (R _ (by decide)).trans h.tweak,(fixed 13).trans h.remainAt,(fixed 12).trans h.parentAt,
      (fixed 17).trans c0,(fixed 18).trans c1,(fixed 19).trans c2,(fixed 20).trans c3⟩
    obtain ⟨endpc,layer,tweak,neg,remaining,parent⟩:=commit_registers u p k c root ci
    obtain ⟨msg,ctr⟩:=commit_data u p k c root ci
    have facts : ∀r:Reg,r∈[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x17,.x21,.x22,.x24,.x25,.x26,.x28,.x29,.x30] → t.getReg r=s.getReg r := by
      intro r hr
      have hr1:r∉commitTouched:=by cases r <;> simp_all [commitTouched]
      have hr2:r∉bodyTouched:=by cases r <;> simp_all [bodyTouched]
      exact (commit_regs u r hr1).trans (R r hr2)
    have frame(x:Word)(away:¬written p k x) : t.getMem x=s.getMem x := by
      apply (commit_frame u p k c root ci x ?_).trans (mem x (fun hit=>away (.inr (.inr hit))))
      intro h;rcases List.mem_cons.mp h with e|e
      · exact away (.inl e)
      · exact away (.inr (.inl e))
    have stable(i:Fin 17) : t.getMem (slot (8*i.val))=s.getMem (slot (8*i.val)) := by
      apply frame;intro hits;have z:=written_range p k _ hits
      have exact_range : (0x11f30≤(slot (8*i.val)).toNat ∧ (slot (8*i.val)).toNat<0xdfff18):=by fin_cases i <;>decide +kernel
      omega
    have sf:Frame s t := by
      intro x hx;apply frame;intro hits;have z:=written_range p k _ hits
      rw [sign_dataBase] at hx;omega
    have hold:=preserved_tables h.tables stable facts
    have stack: t.getReg .x2=sp := (facts _ (by decide)).trans h.stack
    have next (hn:k.val+1<4) : Caller.Input t sk p ⟨k.val+1,hn⟩ := by
      obtain ⟨coord,bits⟩:=next_layout p k hn
      refine ⟨endpc.trans (if_neg (by omega)),stack,layer,parent.trans (congrArg word coord),remaining.trans (congrArg word bits),
        (stable 8).trans h.hh,(stable 9).trans h.maskAt,(stable 10).trans h.routeAt,(frame_sk s t sf).trans h.secret,frame_rodata s t h.rom sf⟩
    have lo:= (finite_parameters (route p) k).2.2.2.2.1
    change height p k≤10 at lo
    refine ⟨(13+19*n)+20,(16+25*n)+20,t,st.trans (commit_step u p k c root ci),by dsimp[n];omega,by dsimp[n];omega,?_⟩
    rw [if_pos ok]
    refine ⟨endpc,next,stack,hold,(commit_regs u _ (by decide)).trans paid,tweak,neg,layer,msg,ctr,?_,frame,facts⟩
    intro j
    let z:=dest (first p k-k.val+j.val)
    have bound:j.val<height p k-1:=by have J:=j.isLt;have C:=h.count;omega
    have keep(i:Fin 3) : t.getMem (z+word (8*i.val))=u.getMem (z+word (8*i.val)) := by
      have hr:copies p k (z+word (8*i.val)):=⟨j.val,bound,i,rfl⟩
      obtain ⟨l,h⟩:=copy_addr p k _ hr
      apply commit_frame u p k c root ci
      simp only [List.mem_cons,List.not_mem_nil,or_false];rintro (eq|eq|eq|eq|eq) <;>rw [eq] at l h
      · fin_cases k <;> contradiction
      all_goals contradiction
    change (t.getMem z,t.getMem (z+8),t.getMem (z+16))=_
    have zero:t.getMem z=u.getMem z:=by simpa only [show word (8*(0:Fin 3).val)=0#64 from rfl,BitVec.add_zero] using keep 0
    have same:(t.getMem z,t.getMem (z+8),t.getMem (z+16))=(u.getMem z,u.getMem (z+8),u.getMem (z+16)):=Prod.ext zero (Prod.ext (keep 1) (keep 2))
    exact same.trans (outerWords j)
  · have a:=header s k p old c h.pc h.stack h.ctr h.divisor h.oldAt h.heightAt h.fuel h.bounded h.paid
    rw [if_neg ok] at a
    obtain ⟨n,fee,t,st,nle,cle,r⟩:=a
    exact ⟨n,fee,t,st,by omega,by omega,if_neg ok ▸ r⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Caller.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
theorem tables_at_call {s t : MachineState} {p : Logical.Position} {k : Fin 4} {sk : SecretKey}
    (tables : Boot.Tables s p) (h : Output s t sk p k) : Boot.Tables t p :=
  ⟨(h.mem _ (by decide)).trans tables.savedMask,(h.mem _ (by decide)).trans tables.baseHeight,
   (h.mem _ (by decide)).trans tables.baseDivisor,(h.regs _ (by decide)).trans tables.packedDest,
   (h.regs _ (by decide)).trans tables.stride,(h.mem _ (by decide)).trans tables.highBase,
   (h.mem _ (by decide)).trans tables.boundsBase,(h.mem _ (by decide)).trans tables.countBase,
   (h.mem _ (by decide)).trans tables.row,(h.mem _ (by decide)).trans tables.routeOffset,
   (h.regs _ (by decide)).trans tables.bin,(h.regs _ (by decide)).trans tables.rbase,(h.regs _ (by decide)).trans tables.rsecond⟩
theorem message_at_call {s t : MachineState} {p : Logical.Position} {k : Fin 4} {sk : SecretKey} {child : Dig}
    (msg : GrindSetup.Message s child) (h : Output s t sk p k) : GrindSetup.Message t child :=
  ⟨(h.mem _ (by decide)).trans msg.limb0,(h.mem _ (by decide)).trans msg.limb1,
   (h.mem _ (by decide)).trans msg.limb2,(h.mem _ (by decide)).trans msg.limb3⟩

theorem reader_pointers {s u t : MachineState} {p : Logical.Position} {k : Fin 4} {sk : SecretKey} {ans : TreeResult}
   (layer : s.getReg .x20=word k.val) (tables : Boot.Tables s p) (h : Output s u sk p k) (tree : Stage.Complete u t p k ans) :
   LimbDivision.Pointers t (route p) k ∧ t.getReg .x20=word k.val ∧ t.getMem (slot 40)=0x11ba0#64 := by
  have preserve (off : Fin 17) : t.getMem (slot (8*off.val))=u.getMem (slot (8*off.val)) := by
    apply tree.mem
    refine ⟨?_,?_,Stage.missed_high p k _ ?_⟩
    · fin_cases off <;> first | (unfold Stage.safe; decide +kernel) | decide +kernel
    · fin_cases off <;> unfold TreeHash.RowsArena.untouched SignLeaf.LeafHash.Outside TreeHash.scratchOutside <;> decide +kernel
    · fin_cases off <;> first | (unfold Stage.safe; decide +kernel) | decide +kernel
  have b:=tables_at_call tables h
  refine ⟨⟨tree.stack,(preserve 11).trans b.savedMask,(preserve 7).trans b.baseHeight,(preserve 6).trans b.baseDivisor,
     (tree.regs .x21 168 rfl).trans h.tableOffset,(tree.regs .x8 208 rfl).trans b.packedDest,(tree.regs .x26 128 rfl).trans b.stride⟩,
     (tree.regs .x20 176 rfl).trans ?_,(preserve 5).trans b.highBase⟩
  exact (h.regs _ (by decide)).trans layer
#print axioms reader_pointers
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
theorem live_slot (p : Logical.Position) (k : Fin 4) (off : Fin 26)
    (live : off.val<17 ∨ 20<off.val) : Stage.frame p k (slot (8*off.val)) := by
  refine ⟨?_,?_,Stage.missed_high p k _ ?_⟩
  · fin_cases off <;> unfold Stage.safe <;> decide +kernel
  · fin_cases off <;> first | (exfalso;exact (by decide : ¬(_<17 ∨ 20<_)) live) | (unfold TreeHash.RowsArena.untouched SignLeaf.LeafHash.Outside TreeHash.scratchOutside;decide +kernel)
  · fin_cases off <;> decide +kernel
theorem reader_full {s u t : MachineState} {p : Logical.Position} {k : Fin 4} {sk : SecretKey} {ans : TreeResult} {child:Dig}
   (layer : s.getReg .x20=word k.val) (tables : Boot.Tables s p) (h : Output s u sk p k) (tree : Stage.Complete u t p k ans)
   (old : GrindSetup.Message s child) (tweak : s.getReg .x18=word (36+256*k.val)) :
   t.pc=0x1ae4#64 ∧ LimbDivision.Pointers t (route p) k ∧ t.getReg .x20=word k.val ∧ t.getMem (slot 40)=0x11ba0#64 ∧
   t.getMem (slot 32)=LimbDivision.rowBase BOUND_offset (route p) ∧ GrindSetup.Constants t p k child ∧ rodata t ∧
   ∀a:Word,Stage.frame p k a → a∉[slot 96,slot 104,slot 112,slot 120,slot 128] → t.getMem a=s.getMem a := by
  have preserve (off : Fin 26) (live : off.val<17 ∨ 20<off.val) := tree.mem _ (live_slot p k off live)
  have read:=reader_pointers layer tables h tree
  have b:=tables_at_call tables h
  have m:=message_at_call old h
  have flag : word (4*(route p).toNat)=GrindSetup.routeBits (route p) := by cases route p <;> rfl
  refine ⟨tree.pc.trans (by rw [h.link];rfl),read.1,read.2.1,read.2.2,(preserve 4 (by decide)).trans b.boundsBase,
    ⟨tree.stack,read.2.1,(preserve 3 (by decide)).trans (b.row.trans flag),(preserve 2 (by decide)).trans b.countBase,
     (preserve 15 (by decide)).trans (h.saved18.trans tweak),(tree.regs .x18 192 rfl).trans h.leaf,(tree.regs .x9 200 rfl).trans h.tree,
     ⟨(preserve 24 (by decide)).trans m.limb0,(preserve 23 (by decide)).trans m.limb1,(preserve 22 (by decide)).trans m.limb2,(preserve 21 (by decide)).trans m.limb3⟩,
     (tree.regs .x24 144 rfl).trans b.rbase,(tree.regs .x25 136 rfl).trans b.rsecond⟩,?_,fun a ha hb=>(tree.mem a ha).trans (h.mem a hb)⟩
  intro a lo hi
  have z:=lo;rw [sign_dataBase] at z
  have high:0xe00000≤a.toNat:=by omega
  have safe : Stage.safe a:=⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩
  exact (tree.mem a ⟨safe,Stage.untouchedHigh _ high,Stage.missed_high p k _ (by omega)⟩).trans (h.args.rom a lo hi)
#print axioms reader_full
end ShrincsGolfCandidate.Caps2833.Signer.Caller
end
