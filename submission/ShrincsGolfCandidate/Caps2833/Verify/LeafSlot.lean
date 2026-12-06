import ShrincsGolfCandidate.Caps2833.Verify.DigestGuardFrame
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterFrame
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.VerifyRoute2
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots
import ShrincsGolfCandidate.Caps2833.Verify.Initial
import ShrincsGolfCandidate.Caps2833.Verify.BootStable

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem inData : ∀r l, accessValid (lenSlot r l) 4=true ∧ caller.toNat≤(lenSlot r l).toNat ∧
  caller.toNat≤(alignToDword (lenSlot r l)).toNat := by intro r l;cases r <;>fin_cases l <;>decide +kernel

#check inData
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem call (s : MachineState) (p:s.pc=0x1a6c#64) (ss:s.getReg .x2=caller) (r : Bool) (l : Fin 4)
    (rr:s.getReg .x11=if r then 1#64 else 0#64) (ll:s.getReg .x12=.ofNat 64 l.val) :
    Steps verifyImage s 34 34 (lengthState s) ∧ (lengthState s).pc=0x1af4#64 ∧
    (lengthState s).getReg .x2=sp ∧ (head s).getReg .x10=lenSlot r l := by

  let a:=b1a6c s
  let b:=b1a9c a
  let c:=b1acc b
  obtain ⟨stepA,pcA,spA⟩:=first_frame s p ss
  obtain ⟨stepB,pcB,spB⟩:=second_frame a pcA spA
  obtain ⟨stepC,pcC,spC⟩:=pointer_frame b pcB
  have ar:a.getReg .x11=s.getReg .x11:=(first_regs s).1
  have al:a.getReg .x12=s.getReg .x12:=(first_regs s).2
  have br:b.getReg .x11=a.getReg .x11:=(second_regs a).1
  have bl:b.getReg .x12=a.getReg .x12:=(second_regs a).2
  have addr:c.getReg .x10=lenSlot r l:=table_pointer b r l (br.trans (ar.trans rr)) (bl.trans (al.trans ll))
  have ok:accessValid (c.getReg .x10) 4=true:=by rw [addr];exact (inData r l).1
  obtain ⟨stepD,pcD,spD⟩:=length_frame c pcC ok
  exact ⟨((stepA.trans stepB).trans stepC).trans stepD,pcD,spD.trans (spC.trans spB),addr⟩
#check call
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem memory_high (s : MachineState) (ss:s.getReg .x2=caller) (a : Word) (high:caller.toNat≤a.toNat) :
    (head s).getMem a=s.getMem a := by
  have below (o : Nat) (ho:o<608) : a≠sp+BitVec.ofNat 64 o := by
    intro e
    have q:=congrArg BitVec.toNat e
    change 0xdffe70≤a.toNat at high
    rw [BitVec.toNat_add,show sp.toNat=0xdffc10 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at q
    omega
  have B (off : Word) (h:off.toNat<608) : a≠sp+off:=by simpa using below off.toNat h
  have base : caller+0xfffffffffffffda0#64=sp:=rfl
  simp only [head,b1acc,b1a9c,b1a6c,Result.toState_getMem,Result.toState_getReg,
    b1accSym.res,b1a9cSym.res,b1a6cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,base]
  have C (off:Word) (lo:(caller+off).toNat<caller.toNat) : a≠caller+off:=by
    intro e;rw [e] at high;omega
  repeat' first | rw [if_neg (B _ (by decide))] | rw [if_neg (C _ (by decide))] | rfl

#check memory_high
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Logical Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem read_length (s : MachineState) (r : Bool) (l : Fin 4) (ss:s.getReg .x2=caller)
    (ro:Initial.ReadOnly s) (addr:(head s).getReg .x10=lenSlot r l) :
    (lengthState s).getReg .x28=.ofNat 64 (params r l.val).len := by
  have same:(head s).getWord32 (lenSlot r l)=s.getWord32 (lenSlot r l):=by
    unfold MachineState.getWord32
    rw [memory_high s ss _ (inData r l).2.2]
  change LoadKind.read (head s) ((head s).getReg .x10+signExtend12 0#12) .wu=_
  have noOffset (x:Word) : x+signExtend12 0#12=x:=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt x.isLt]
  rw [noOffset,addr]
  change ((head s).getWord32 (lenSlot r l)).zeroExtend 64=_
  rw [same]
  apply BitVec.eq_of_toNat_eq
  have obs: (s.getWord32 (lenSlot r l)).toNat=(params r l.val).len:=(layout_loaded ro r l).1
  simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,obs]

#check read_length
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

private theorem first_format (s:MachineState) (stack:s.getReg .x2=caller) (q:Word):
    (b1a6c s).getMem q=
      if q=sp+520#64 then s.getReg .x26 else
      if q=sp+528#64 then s.getReg .x25 else
      if q=sp+536#64 then s.getReg .x24 else
      if q=sp+544#64 then s.getReg .x23 else
      if q=sp+552#64 then s.getReg .x22 else
      if q=sp+560#64 then s.getReg .x21 else
      if q=sp+568#64 then s.getReg .x20 else
      if q=sp+576#64 then s.getReg .x19 else
      if q=sp+584#64 then s.getReg .x18 else
      if q=sp+592#64 then s.getReg .x9 else
      if q=sp+600#64 then s.getReg .x8 else
      s.getMem q:=by
  simp only [b1a6c,b1a6cSym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  rfl

private theorem first_saved (s:MachineState) (stack:s.getReg .x2=caller) (r:Reg) (off:Nat)
    (slot:LeafHash.slot r=some off) (earlier:off≠512):
    (b1a6c s).getMem (sp+.ofNat 64 off)=s.getReg r:=by
  rw [first_format s stack]
  cases r <;>simp [LeafHash.slot] at slot <;>subst off <;>first | contradiction | rfl

private theorem second_format (s:MachineState) (stack:s.getReg .x2=sp) (q:Word):
    (b1a9c s).getMem q=
       if q=sp+408#64 then 0#64 else if q=sp+400#64 then 0#64 else
       if q=sp+392#64 then 0#64 else if q=sp+384#64 then 0#64 else
       if q=sp+376#64 then 0#64 else if q=sp+368#64 then 0#64 else
       if q=sp+360#64 then 0#64 else if q=sp+512#64 then s.getReg .x27 else s.getMem q:=by
  simp only [b1a9c,b1a9cSym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]

private theorem range (s:MachineState) (stack:s.getReg .x2=caller):
    (b1a6c s).getReg .x2=sp:=by
  change s.getReg .x2+0xfffffffffffffda0#64=sp;rw [stack];rfl

theorem saved (s:MachineState) (stack:s.getReg .x2=caller) : LeafHash.Saved s (lengthState s) :=by
  intro r o ho
  change (b1a9c (b1a6c s)).getMem (sp+.ofNat 64 o)=s.getReg r
  let a:=b1a6c s
  rw [second_format _ (range s stack)]
  by_cases last:o=512
  · subst o
    have reg:r=.x27:=by cases r <;>simp_all [LeafHash.slot]
    subst r;rfl
  · have size:520≤o ∧ o≤600:=by cases r <;>simp [LeafHash.slot] at ho <;>omega
    have no (value:Word) (h:value.toNat≤512):sp+.ofNat 64 o≠sp+value:=by
      intro e
      have eq:=congrArg BitVec.toNat e
      rw [BitVec.toNat_add,BitVec.toNat_add,show sp.toNat=14679056 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      omega
    repeat' rw [if_neg (no _ (by decide))]
    exact first_saved s stack r o ho last

theorem initialized (s:MachineState) (stack:s.getReg .x2=caller) (off:Nat)
    (inside:360≤off ∧ off≤408) (aligned:off%8=0):
    (lengthState s).getMem (sp+.ofNat 64 off)=0#64:=by
  change (b1a9c (b1a6c s)).getMem (sp+.ofNat 64 off)=0#64
  rw [second_format _ (range s stack)]
  have possibilities:off=360 ∨off=368 ∨off=376 ∨off=384 ∨off=392 ∨off=400 ∨off=408:=by omega
  rcases possibilities with e|e|e|e|e|e|e <;>subst off <;>rfl

theorem outside (s:MachineState) (ss:s.getReg .x2=caller) (a:Word) (out:a.toNat<sp.toNat ∨ caller.toNat≤a.toNat) :
    (lengthState s).getMem a=s.getMem a:=by
  rcases out with small|high
  · have B (off:Word) (h:off.toNat<608) : a≠sp+off:=by
      intro e;rw [e] at small
      rw [BitVec.toNat_add,show sp.toNat=14679056 from rfl,Nat.mod_eq_of_lt (by omega)] at small
      omega
    have base:caller+0xfffffffffffffda0#64=sp:=rfl
    change (head s).getMem a=_
    simp only [head,b1acc,b1a9c,b1a6c,Result.toState_getMem,Result.toState_getReg,
      b1accSym.res,b1a9cSym.res,b1a6cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ss,base]
    have C (off:Word) (h:sp.toNat≤(caller+off).toNat):a≠caller+off:=by intro e;rw [e] at small;omega
    repeat' first | rw [if_neg (B _ (by decide))] | rw [if_neg (C _ (by decide))] | rfl
  · exact memory_high s ss a high
#print axioms saved
#print axioms initialized
#print axioms outside
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical DigitInput
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

structure Before (s:MachineState) (r:Bool) (l:Fin 4) (lf tree:Nat) : Prop where
 stack:s.getReg .x2=sp
 route:s.getReg .x11=if r then 1#64 else 0#64
 row:s.getReg .x12=.ofNat 64 l.val
 leaf:s.getReg .x13=.ofNat 64 lf
 parent:s.getReg .x14=.ofNat 64 tree
 skip:s.getReg .x15=0xffffffffffffffff#64
 factor:s.getReg .x7=22193#64
 head:s.getReg .x8=.ofNat 64 (256*l.val+4096*lf)

private theorem picked_preserved (s:MachineState) (r:Bool) (l:Fin 4) :
    RegsPreserved [.x5,.x10,.x29] s (picked s r l):=by
  have a (v:MachineState):RegsPreserved [.x5,.x10,.x29] v (b1af4 v):=by
    intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  have b (v:MachineState):RegsPreserved [.x5,.x10,.x29] v (b1b08 v):=by
    intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  have c (v:MachineState):RegsPreserved [.x5,.x10,.x29] v (b1b24 v):=by
    intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  have d (v:MachineState):RegsPreserved [.x5,.x10,.x29] v (b1b1c v):=by
    intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  intro k hk
  have prior: (fork s).getReg k=s.getReg k:=(b (b1af4 s) k hk).trans (a s k hk)
  unfold picked;split
  · exact (c _ k hk).trans prior
  · exact (d _ k hk).trans prior

private theorem capture (lf:Nat) (fit:lf<2^32) :
    (if BitVec.ult 0#64 (0xffffffffffffffff#64 ^^^ BitVec.ofNat 64 lf) then 1#64 else 0#64)+0xffffffffffffffff#64=0#64 :=by
  have neq:(0xffffffffffffffff#64 ^^^ BitVec.ofNat 64 lf)≠0#64:=by
    intro e
    have same:0xffffffffffffffff#64=BitVec.ofNat 64 lf:=BitVec.xor_eq_zero_iff.mp e
    have q:=congrArg BitVec.toNat same
    rw [show (0xffffffffffffffff#64).toNat=18446744073709551615 from rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at q
    omega
  have pos:0<(0xffffffffffffffff#64 ^^^ BitVec.ofNat 64 lf).toNat:=by
    by_contra q;apply neq;apply BitVec.eq_of_toNat_eq;change _=0;omega
  rw [if_pos (show BitVec.ult 0#64 _=true from decide_eq_true pos)];rfl

theorem ready_regs (s:MachineState) (r:Bool) (l:Fin 4) (lf tree:Nat) (small:lf<2^32)
    (env:Before s r l lf tree):
    let t:=ready s r l
    Work t l lf tree ∧ t.getReg .x30=0#64 ∧ t.getReg .x23=DigitStore.src ∧
    t.getReg .x20=24#64 ∧ t.getReg .x13=DigitInput.caps r l ∧
    (∀k,k∈[Reg.x1,.x6,.x16,.x17,.x28]→t.getReg k=s.getReg k) :=by
  let v:=picked s r l
  let u:=b1b30 v
  have keep:=picked_preserved s r l
  have ss:v.getReg .x2=sp:=(keep _ (by decide)).trans env.stack
  have us:u.getReg .x2=sp:=ss
  have ix:v.getReg .x12=.ofNat 64 l.val:=(keep _ (by decide)).trans env.row
  have bv:v.getReg .x11=if r then 1#64 else 0#64:=(keep _ (by decide)).trans env.route
  have f:v.getReg .x15=0xffffffffffffffff#64:=(keep _ (by decide)).trans env.skip
  have leaf:v.getReg .x13=.ofNat 64 lf:=(keep _ (by decide)).trans env.leaf
  have hd:v.getReg .x8=.ofNat 64 (256*l.val+4096*lf):=(keep _ (by decide)).trans env.head
  refine ⟨⟨ss,?_,?_,rfl,(keep _ (by decide)).trans env.factor,rfl,?_,(keep _ (by decide)).trans env.parent⟩,rfl,?_,rfl,?_,?_⟩
  · change v.getReg .x2+480#64=_;rw [ss]
  · change (if BitVec.ult 0#64 (v.getReg .x15 ^^^ v.getReg .x13) then 1#64 else 0#64)+0xffffffffffffffff#64=_
    rw [f,leaf,capture _ small]
  · change v.getReg .x8+24#64=_
    rw [hd];apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (24#64).toNat=24 from rfl];omega
  · change u.getReg .x2+32#64=DigitStore.src;rw [us];rfl
  · change (b1b60 (b1b30 v)).getReg .x13=_
    simp only [b1b60,b1b30,b1b60Sym.res,b1b30Sym.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,ix,bv]
    cases r <;>fin_cases l <;>rfl
  · intro k hk
    have a (v:MachineState):RegsPreserved [.x5,.x7,.x8,.x9,.x10,.x13,.x18,.x19,.x30,.x31] v (b1b30 v):=by
      intro q hq;cases q <;>first | exact False.elim (hq (by decide)) | rfl
    have b (u:MachineState):RegsPreserved [.x10,.x11,.x13,.x15,.x19,.x20,.x21,.x22,.x23] u (b1b60 u):=by
      intro q hq;cases q <;>first | exact False.elim (hq (by decide)) | rfl
    have useA:k∉[Reg.x5,.x7,.x8,.x9,.x10,.x13,.x18,.x19,.x30,.x31]:=by cases k <;>simp_all
    have useB:k∉[Reg.x10,.x11,.x13,.x15,.x19,.x20,.x21,.x22,.x23]:=by cases k <;>simp_all
    have useK:k∉[Reg.x5,.x10,.x29]:=by cases k <;>simp_all
    exact (b _ k useB).trans ((a _ k useA).trans (keep k useK))
#print axioms ready_regs
end ShrincsGolfCandidate.Caps2833.Verify.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem seed (l:Fin 4) (lf:Nat) (fit:lf<2^20) :
    (((BitVec.ofNat 64 lf<<<32)>>>20)+(BitVec.ofNat 64 l.val<<<8))=BitVec.ofNat 64 (256*l.val+4096*lf):=by
  apply BitVec.eq_of_toNat_eq
  have sm:=l.isLt
  simp only [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem stage (s:MachineState) (p:s.pc=0x1a6c#64) (r:Bool) (l:Fin 4) (lf tree:Nat)
    (env:LeafCall.Args s r l lf tree) (ro:Initial.ReadOnly s) (small:lf<2^20):
    let a:=lengthState s
    Steps verifyImage s 34 34 a ∧ a.pc=0x1af4#64 ∧ LeafBegin.Inputs a r l ∧
    LeafBegin.Before a r l lf tree ∧ a.getReg .x6=LeafHash.result ∧
    a.getReg .x1=0x1848#64 ∧ a.getReg .x16=DigitInput.digitsBase ∧ a.getReg .x17=DigitInput.opens r l:=by
  obtain ⟨step,branch,stack,ptr⟩:=call s p env.stack r l env.route env.layerId
  have len:=read_length s r l env.stack ro ptr
  let v:=b1a6c s
  let w:=b1a9c v
  have k:w.getReg .x8=s.getReg .x12<<<8:=rfl
  have lfWord:w.getReg .x13=BitVec.ofNat 64 lf:=env.leaf
  have h8:(lengthState s).getReg .x8=BitVec.ofNat 64 (256*l.val+4096*lf):=by
    change (((w.getReg .x13<<<32)>>>20)+w.getReg .x8)=_
    rw [k,lfWord,env.layerId,seed _ _ small]
  exact ⟨step,branch,⟨stack,env.route,env.layerId,len⟩,
    ⟨stack,env.route,env.layerId,env.leaf,env.treeId,env.skip,rfl,h8⟩,env.result,env.link,env.digits,env.nodes⟩
#print axioms stage
end ShrincsGolfCandidate.Caps2833.Verify.LeafPrologue
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical LeafPrefix
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

theorem ready_memory (s:MachineState) (r:Bool) (l:Fin 4) (lf tree:Nat) (env:Before s r l lf tree) (q:Word) :
  (ready s r l).getMem q=if q=LeafHash.src then BitVec.ofNat 64 (28+256*l.val+4096*lf+2^24*tree) else s.getMem q:=by
  have after:(ready s r l).getMem q=(b1af4 s).getMem q:=by unfold ready picked;split <;>rfl
  rw [after]
  simp only [b1af4,b1af4Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,env.stack,env.head,env.parent]
  change (if q=LeafHash.src then (BitVec.ofNat 64 tree<<<24)+BitVec.ofNat 64 (256*l.val+4096*lf)+28#64 else s.getMem q)=_
  split
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,show (28#64).toNat=28 from rfl,Nat.shiftLeft_eq];omega
  · rfl

theorem initial_prefix (s:MachineState) (r:Bool) (l:Fin 4) (lf tree:Nat) (env:Before s r l lf tree)
    (zeroed:∀ off:Nat,360≤off ∧ off≤408 → off%8=0→s.getMem (sp+.ofNat 64 off)=0#64):
    State (ready s r l) [] (params r l.val).len l lf tree:=by
  have dims:20≤(params r l.val).len ∧ (params r l.val).len≤23:=by cases r <;>fin_cases l <;>decide +kernel
  have slot : ∀ i : Fin 47, LeafHash.src+BitVec.ofNat 64 (8*i.val)=sp+BitVec.ofNat 64 (32+8*i.val) := by decide +kernel
  have no : ∀ i : Fin 47, 0 < i.val → LeafHash.src+BitVec.ofNat 64 (8*i.val) ≠ LeafHash.src := by decide +kernel
  refine ⟨⟨by simp,dims.2⟩,by simp,?_,fun j=>Fin.elim0 j,?_,?_⟩
  · rw [ready_memory _ _ _ _ _ env,if_pos rfl]
  · intro i bound
    rw [ready_memory _ _ _ _ _ env,if_neg (no i (by omega)),slot]
    apply zeroed
    · have h:=i.isLt;omega
    · omega
  · rw [ready_memory _ _ _ _ _ env,if_neg (by decide : DigitStore.maskAddr≠LeafHash.src)]
    exact zeroed 408 (by decide) (by decide)
#print axioms initial_prefix
end ShrincsGolfCandidate.Caps2833.Verify.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathLoad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffe70#64
def basePtr (r:Bool) (l:Fin 4):Word:=address (HHBASE_offset+4*layer r l)
def addr (l:Fin 4) (j:Fin 10):Word:=.ofNat 64 (0x11c00+24*(outerBase l+(j.val-1)))
def counterBias (l:Fin 4):Word:=.ofNat 64 (2^64-(l.val+1))
def hhBase (l:Fin 4) : Nat := outerBase l+l.val
def scaled (s : MachineState) := rv64_mulhu (((s.getReg .x27+s.getReg .x13+s.getReg .x5) <<< 32))
  (s.getMem (s.getReg .x2+112#64)) + BinOp.eval (.w .add) (s.getReg .x9) 0xfffffffffffffc00#64

theorem computed : ∀ l : Fin 4,∀ j : Fin 10, j.val≠0 →
    rv64_mulhu (((counterBias l+BitVec.ofNat 64 j.val+BitVec.ofNat 64 (hhBase l)) <<< 32)) 0x1800000000#64 +
        BinOp.eval (.w .add) 0x12000#64 0xfffffffffffffc00#64 = addr l j ∧
    accessValid (addr l j) 8=true ∧ accessValid (addr l j+8#64) 8=true ∧
    accessValid (addr l j+16#64) 8=true := by decide +kernel

theorem table (s : MachineState) (ro:Initial.ReadOnly s) (r : Bool) (l : Fin 4) :
    (s.getWord32 (basePtr r l)).signExtend 64=BitVec.ofNat 64 (hhBase l) := by
  let v:=s.getWord32 (basePtr r l)
  have read:v.toNat=((List.range l.val).map (fun i=>(params r i).height)).sum:=(layout_loaded ro r l).2.2.2.2.2.2
  have values : ∀r l,((List.range l.val).map (fun i=>(params r i).height)).sum=hhBase l ∧ hhBase l<32:=by decide +kernel
  obtain ⟨eq,sm⟩:=values r l
  rw [eq] at read
  have asWord:v=BitVec.ofNat 32 (hhBase l):=by
    apply BitVec.eq_of_toNat_eq
    rw [read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change v.signExtend 64=_
  rw [asWord]
  fin_cases l <;>rfl

theorem first (s : MachineState) (pc:s.pc=0x1934#64) (d:s.getReg .x13=0#64) :
    Steps verifyImage s 4 4 (b1934 s) ∧ (b1934 s).pc=0x1970#64 ∧
    ((b1934 s).getReg .x5,(b1934 s).getReg .x7,(b1934 s).getReg .x28)=
      (s.getReg .x19,s.getReg .x15,s.getReg .x16) := by
  refine ⟨b1934_steps s pc (by trivial),?_,rfl⟩
  change (if s.getReg .x13==0#64 then _ else _)=_
  rw [d];rfl

abbrev start (s : MachineState):=b1944 (b1934 s)
abbrev later (s : MachineState):=b1948 (start s)

theorem tail (s : MachineState) (pc:s.pc=0x1934#64) (r : Bool) (l : Fin 4) (j : Fin 10)
    (nonzero:j.val≠0) (ro:Initial.ReadOnly s) (ss:s.getReg .x2=sp)
    (base:s.getReg .x14=basePtr r l) (d:s.getReg .x13=.ofNat 64 j.val)
    (bias:s.getReg .x27=counterBias l) (items:s.getReg .x9=0x12000#64)
    (scale:s.getMem (sp+112#64)=0x1800000000#64) :
    Steps verifyImage s 15 18 (later s) ∧ (later s).pc=0x1970#64 ∧
    ((later s).getReg .x5,(later s).getReg .x7,(later s).getReg .x28)=
      (s.getMem (addr l j),s.getMem (addr l j+8#64),s.getMem (addr l j+16#64)) := by
  have not0:s.getReg .x13≠0#64:=by
    rw [d];intro eq
    have a:=congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have b:=j.isLt;omega)] at a
    exact nonzero a
  have pc1:(b1934 s).pc=0x1944#64:=by
    change (if s.getReg .x13==0#64 then _ else _)=_
    simp [not0,E.eval]
  have atBase:(b1934 s).getReg .x14=basePtr r l:=base
  have loadOK:accessValid (basePtr r l) 4=true:=by cases r <;>fin_cases l <;>decide +kernel
  have one:=b1934_steps s pc (by trivial)
  have read:=b1944_steps (b1934 s) pc1 (by rw [atBase];simpa [signExtend12] using loadOK)
  have val:(start s).getReg .x5=BitVec.ofNat 64 (hhBase l):=by
    change LoadKind.read (b1934 s) ((b1934 s).getReg .x14+signExtend12 0#12) .w=_
    have zero (a:Word) : a+signExtend12 0#12=a:=by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,show (signExtend12 0#12).toNat=0 from rfl,Nat.add_zero,Nat.mod_eq_of_lt a.isLt]
    rw [zero,atBase]
    exact table s ro r l
  obtain ⟨eq,ok0,ok1,ok2⟩:=computed l j nonzero
  have sz:scaled (start s)=addr l j:=by
    unfold scaled
    have A:(start s).getReg .x27=counterBias l:=bias
    have B:(start s).getReg .x13=.ofNat 64 j.val:=d
    have C:(start s).getReg .x9=0x12000#64:=items
    have D:(start s).getMem ((start s).getReg .x2+112#64)=0x1800000000#64:=by change s.getMem (s.getReg .x2+112#64)=_;rw [ss,scale]
    rw [A,B,C,D,val,eq]
  have ss':(start s).getReg .x2=sp:=ss
  have afterPc:(start s).pc=0x1948#64:=by change (b1934 s).pc+4#64=_;rw [pc1];rfl
  have valid (u:MachineState) (su:u.getReg .x2=sp) (whereAt:scaled u=addr l j) : b1948Sym.res.obligs u :=by
    simp only [Result.obligs,b1948Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    unfold scaled at whereAt
    simp only [BinOp.eval] at whereAt
    rw [su] at whereAt ⊢
    rw [show (32#64).toNat%64=32 from rfl,whereAt,BitVec.add_zero]
    exact ⟨ok2,ok1,ok0,by decide⟩
  have last:=b1948_steps (start s) afterPc (valid _ ss' sz)
  refine ⟨(one.trans read).trans last,rfl,?_⟩
  change ((start s).getMem (scaled (start s)),(start s).getMem (scaled (start s)+8#64),
    (start s).getMem (scaled (start s)+16#64))=_
  rw [sz];rfl

#print axioms tail
end ShrincsGolfCandidate.Caps2833.Verify.PathLoad
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical MergeCall
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 550000
def writes : List Reg := [.x5,.x7,.x10,.x11,.x12,.x13,.x28,.x29,.x30,.x31]
def free (a:Word) := a.toNat<sp.toNat+168 ∨sp.toNat+296≤a.toNat
structure Frame (s t:MachineState) : Prop where
 regs:RegsPreserved writes s t
 mem:∀ a,free a→t.getMem a=s.getMem a
theorem Frame.trans {s t u:MachineState} (st:Frame s t) (tu:Frame t u) :Frame s u :=
  ⟨fun k hk=>(tu.regs k hk).trans (st.regs k hk),fun a ha=>(tu.mem a ha).trans (st.mem a ha)⟩
private theorem blocked (a:Word) (ha:free a) (off:Word) (inside:168≤off.toNat ∧ off.toNat<296):a≠sp+off:=by
 intro e
 have eq:=congrArg BitVec.toNat e
 simp only [BitVec.toNat_add,show sp.toNat=14679664 from rfl,Nat.mod_eq_of_lt (by omega:14679664+off.toNat<2^64)] at eq
 change a.toNat<14679664+168 ∨14679664+296≤a.toNat at ha
 omega
private theorem keep_b1934 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1934 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem keep_b1944 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1944 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem keep_b1948 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1948 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem keep_b1970 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1970 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem keep_b18b4 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b18b4 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    simp only [b18b4,b18b4Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
    repeat' first | rw [if_neg (blocked a ha _ (by decide))] | rfl
private theorem keep_b18e4 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b18e4 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem keep_b19a0 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b19a0 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    simp only [b19a0,b19a0Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
    repeat' first | rw [if_neg (blocked a ha _ (by decide))] | rfl
private theorem keep_b19d0 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b19d0 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem keep_b19dc (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b19dc s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem keep_b18f0 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b18f0 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    simp only [b18f0,b18f0Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,stack]
    repeat' first | rw [if_neg (blocked a ha _ (by decide))] | rfl
private theorem keep_b1920 (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1920 s) :=by
  constructor
  · intro k hk;cases k <;>first | exact False.elim (hk (by decide)) | rfl
  · intro a ha
    rfl
private theorem oracle (s:MachineState) (ans:BitVec 256) (dest:s.getReg .x12=dst):Frame s (writeHash s ans) :=by
  constructor
  · intro k _;exact writeHash_getReg _ _ _
  · intro a ha
    apply writeHash_getMem_ne
    all_goals rw [dest]
    all_goals first
      | exact blocked a ha 200#64 (by decide)
      | exact blocked a ha 208#64 (by decide)
      | exact blocked a ha 216#64 (by decide)
      | exact blocked a ha 224#64 (by decide)
theorem first (s:MachineState) (stack:s.getReg .x2=sp):Frame s (b1934 s):=keep_b1934 _ stack
theorem tail (s:MachineState) (stack:s.getReg .x2=sp):Frame s (PathLoad.later s):=
  ((keep_b1934 s stack).trans (keep_b1944 _ stack)).trans (keep_b1948 _ stack)
theorem even (s:MachineState) (ans:BitVec 256) (stack:s.getReg .x2=sp):
    Frame s (evenAfter (b1970 s) ans):=by
  let t:=b1970 s
  let p:=evenPre t
  let u:=writeHash p ans
  have tstack:t.getReg .x2=sp:=stack
  have pre:Frame s p:=((keep_b1970 s stack).trans (keep_b18b4 t tstack)).trans (keep_b18e4 _ tstack)
  have pd:p.getReg .x12=dst:=by change t.getReg .x2+200#64=dst;rw [tstack];rfl
  have hashed:=pre.trans (oracle p ans pd)
  have ss:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans stack
  exact (hashed.trans (keep_b18f0 u ss)).trans (keep_b1920 _ ss)
theorem even_iteration (s:MachineState) (ans:BitVec 256) (j h:Fin 11)
    (counter:s.getReg .x13=.ofNat 64 j.val) (height:s.getReg .x24=.ofNat 64 h.val):
    let t:=evenAfter (b1970 s) ans
    t.getReg .x13=.ofNat 64 (j.val+1) ∧ t.pc=(if h.val<j.val+2 then 0x156c#64 else 0x1934#64):=by
  let u:=writeHash (evenPre (b1970 s)) ans
  have ix:u.getReg .x13=.ofNat 64 j.val:=(writeHash_getReg _ _ _).trans counter
  have lim:u.getReg .x24=.ofNat 64 h.val:=(writeHash_getReg _ _ _).trans height
  exact iteration u j h ix lim
theorem odd (s:MachineState) (ans:BitVec 256) (stack:s.getReg .x2=sp):
    Frame s (oddAfter (b1970 s) ans):=by
  let t:=b1970 s
  let p:=oddPre t
  let u:=writeHash p ans
  have tstack:t.getReg .x2=sp:=stack
  have pre:Frame s p:=((keep_b1970 s stack).trans (keep_b19a0 t tstack)).trans (keep_b19d0 _ tstack)
  have pd:p.getReg .x12=dst:=by change t.getReg .x2+200#64=dst;rw [tstack];rfl
  have hashed:=pre.trans (oracle p ans pd)
  have ss:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans stack
  exact ((hashed.trans (keep_b19dc u ss)).trans (keep_b18f0 _ ss)).trans (keep_b1920 _ ss)
theorem odd_iteration (s:MachineState) (ans:BitVec 256) (j h:Fin 11)
    (counter:s.getReg .x13=.ofNat 64 j.val) (height:s.getReg .x24=.ofNat 64 h.val):
    let t:=oddAfter (b1970 s) ans
    t.getReg .x13=.ofNat 64 (j.val+1) ∧ t.pc=(if h.val<j.val+2 then 0x156c#64 else 0x1934#64):=by
  let u:=writeHash (oddPre (b1970 s)) ans
  have ix:u.getReg .x13=.ofNat 64 j.val:=(writeHash_getReg _ _ _).trans counter
  have lim:u.getReg .x24=.ofNat 64 h.val:=(writeHash_getReg _ _ _).trans height
  exact iteration (b19dc u) j h ix lim
#print axioms even
#print axioms odd
#print axioms even_iteration
#print axioms odd_iteration
end ShrincsGolfCandidate.Caps2833.Verify.PathFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.RankCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffe70#64
abbrev digits:Word:=0xdfff01#64
structure Inputs (s : MachineState) (r : Bool) (l : Fin 4) (rank : Nat) : Prop where
  target : s.pc = 0x1020#64
  returnPc : s.getReg .x1 = 0x17f0#64
  stack : s.getReg .x2 = sp
  row : s.getReg .x10 = .ofNat 64 (layer r l)
  value : pairNat (s.getReg .x11) (s.getReg .x12) = rank
  output : s.getReg .x13=digits
  rom : Loaded false s

theorem word_mem (s : MachineState) (ss:s.getReg .x2=sp) (a : Word) :
  (b17d4 s).getMem a=(if a=sp+72 then s.getReg .x1 else s.getMem a) := by
  simp only [b17d4,Result.toState_getMem,b17d4Sym.res,memEval,Addr.eval,E.eval,ss]
  rfl

theorem enter (s : MachineState) (ps:s.pc=0x17d4#64) (ss:s.getReg .x2=sp)
    (r : Bool) (l : Fin 4) (row:s.getReg .x10=.ofNat 64 (layer r l)) (rank : Nat)
    (digitsOf:pairNat (s.getReg .x11) (s.getReg .x12)=rank) (ro:Initial.ReadOnly s) :
  Steps verifyImage s 7 7 (b17d4 s) ∧ Inputs (b17d4 s) r l rank ∧
  (b17d4 s).getMem (sp+72)=s.getReg .x1 := by
  have run:=b17d4_steps s ps (by simp [Result.obligs,b17d4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide)
  have nextRead:Initial.ReadOnly (b17d4 s):=ro.preserve (by
    intro a hi
    rw [word_mem s ss]
    apply if_neg
    intro e
    rw [e] at hi
    change 16337216≤14679736 at hi; omega)
  refine ⟨run,⟨rfl,rfl,ss,?_,digitsOf,?_,loaded nextRead⟩,by rw [word_mem s ss,if_pos rfl]⟩
  · change BinOp.eval (.w .add) (s.getReg .x10) 0#64=_
    rw [row];cases r <;>fin_cases l <;>rfl
  · change s.getReg .x2+145#64=digits
    rw [ss];rfl

#print axioms enter
end ShrincsGolfCandidate.Caps2833.Verify.RankCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.RankCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Parameters
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev privateSp:Word:=0xdffdf0#64
def untouched (a:Word) := (a.toNat<privateSp.toNat ∨ sp.toNat≤a.toNat) ∧
  (a.toNat<0xdfff00 ∨ 0xdfff18≤a.toNat)
private theorem area (r:Bool) (l:Fin 4) : OutputBuffer false privateSp digits (params r l.val).len :=by
  constructor
  · exact ⟨by decide,by decide⟩
  · cases r <;>fin_cases l <;>decide +kernel
  · exact Or.inl (by decide)
private theorem clean (r:Bool) (l:Fin 4) (a:Word) (h:untouched a) :
    (∀j,j<128 → j%8=0 → a≠byteAt privateSp j) ∧
      FrameOutside alignToDword digits 0 (params r l.val).len a :=by
  obtain ⟨outside,notBuf⟩:=h
  have bound:(params r l.val).len≤23:=by cases r <;>fin_cases l <;>decide +kernel
  refine ⟨?_,?_⟩
  · intro j less _ e
    have q:=congrArg BitVec.toNat e
    rw [BitVec.toNat_add,show privateSp.toNat=14679536 from rfl,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at q
    change a.toNat<14679536 ∨ 14679664≤a.toNat at outside
    omega
  · intro j _ hi e
    have q:=congrArg BitVec.toNat e
    rw [alignToDword_toNat,(area r l).value j (by simpa only [Nat.zero_add] using hi)] at q
    change a.toNat<14679808 ∨ 14679832≤a.toNat at notBuf
    change a.toNat=14679809+j-(14679809+j)%8 at q
    omega

/-- All signed ABI registers, precise digit bytes and the complete read-only ROM survive the real call. -/
theorem returned (s:MachineState) (p:s.pc=0x17d4#64) (ss:s.getReg .x2=sp)
    (r:Bool) (l:Fin 4) (row:s.getReg .x10=.ofNat 64 (layer r l))
    (rank:Nat) (rk:pairNat (s.getReg .x11) (s.getReg .x12)=rank)
    (ro:Initial.ReadOnly s) (inside:rank<(params r l.val).words) :
    let z:=params r l.val
    ∃ (n c:Nat) (t:MachineState), n≤74+909*z.len ∧ c≤83+939*z.len ∧
      Steps verifyImage s n c t ∧ t.pc=0x17f0#64 ∧ t.getReg .x2=sp ∧ Initial.ReadOnly t ∧
      (∀ j,j<z.len→t.getByte (byteAt digits j)=.ofNat 8 (Logical.digits z rank j)) ∧
      (∀ a,untouched a → t.getMem a=if a=sp+72 then s.getReg .x1 else s.getMem a) ∧
      (∀ i:Fin 13,t.getReg (savedReg i)=(b17d4 s).getReg (savedReg i)) :=by
  obtain ⟨call,arg,_⟩:=enter s p ss r l row rank rk ro
  obtain ⟨n,c,t,sn,sc,body,ret,bytes,mem,stack,_,_,saved⟩:=VerifyUnrankABI.run
    (b17d4 s) arg.target arg.rom r l privateSp digits rank arg.value inside arg.row arg.output
    arg.stack (area r l) (by decide) (by rw [arg.returnPc];rfl)
  have frame (a:Word) (out:untouched a):t.getMem a=if a=sp+72 then s.getReg .x1 else s.getMem a:=
    (mem a (clean r l a out).1 (clean r l a out).2).trans (word_mem s ss a)
  have readonly:Initial.ReadOnly t:=ro.preserve (by
    intro a top
    have out:untouched a:=⟨Or.inr (by change 14679664≤a.toNat;omega),Or.inr (by omega)⟩
    rw [frame a out,if_neg];intro eq;rw [eq] at top;change 16337216≤14679736 at top;omega)
  exact ⟨7+n,7+c,t,by omega,by omega,call.trans body,ret.trans arg.returnPc,stack.trans arg.stack,readonly,bytes,frame,saved⟩

#print axioms returned
end ShrincsGolfCandidate.Caps2833.Verify.RankCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.AfterRank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
abbrev sp:Word:=RankCall.sp
structure Input (s:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat) : Prop where
 stack:s.getReg .x2=sp
 layer:s.getReg .x10=.ofNat 64 (Parameters.layer (route p) l)
 value:pairNat (s.getReg .x11) (s.getReg .x12)=rank
 index:s.getReg .x30=.ofNat 64 l.val
 route:s.getMem (sp+8#64)=if Logical.route p then 1#64 else 0#64
 offset:s.getMem (sp+104#64)=if Logical.route p then 16#64 else 0#64
 stride:s.getMem (sp+96#64)=.ofNat 64 (4*l.val)
 leaf:s.getReg .x27=.ofNat 64 (leafId p l)
 parent:s.getReg .x18=.ofNat 64 (treeId p l)
 ro:Initial.ReadOnly s
 material:Wire.RV.outputAt s (Logical.route p) m

def free (q:Word):Prop:=RankCall.untouched q ∧ q≠sp+72#64 ∧ q≠sp+80#64
structure Result (s u:MachineState) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat):Prop where
 pc:u.pc=0x1a6c#64
 env:LeafCall.Args u (route p) l (leafId p l) (treeId p l)
 ro:Initial.ReadOnly u
 material:Wire.RV.outputAt u (route p) m
 digitsAt:∀j:Fin 23,j.val<(params (route p) l.val).len→
   u.getByte (DigitInput.digitsBase+.ofNat 64 j.val)=.ofNat 8 (digits (params (route p) l.val) rank j.val)
 memory:∀q, free q→u.getMem q=s.getMem q
 stored:u.getMem (sp+72#64)=s.getReg .x1 ∧ u.getMem (sp+80#64)=.ofNat 64 l.val
 saved:∀ k o,LeafHash.slot k=some o → k≠.x22 → u.getReg k=s.getReg k

theorem call (s:MachineState) (pc:s.pc=0x17d4#64) (p:Position) (l:Fin 4) (m:Wire.Material) (rank:Nat)
    (env:Input s p l m rank) (inside:rank<(params (route p) l.val).words):
    let z:=params (route p) l.val
    ∃n c u,n≤96+909*z.len ∧ c≤108+939*z.len ∧ Steps verifyImage s n c u ∧ Result s u p l m rank:=by
  let r:=route p;let z:=params r l.val
  obtain ⟨n,c,t,sn,sc,body,ret,stack,ro,bytes,mem,regs⟩:=RankCall.returned s pc env.stack r l env.layer rank env.value env.ro inside
  have narrow (q:Word) (hq:RankCall.untouched q) (ne:q≠sp+72#64):t.getMem q=s.getMem q:=by rw [mem q hq];exact if_neg ne
  have pre:LeafCall.Input t r l (leafId p l) (treeId p l):=
    ⟨stack,(narrow _ (by unfold RankCall.untouched;decide) (by decide)).trans env.offset,(narrow _ (by unfold RankCall.untouched;decide) (by decide)).trans env.stride,
      (narrow _ (by unfold RankCall.untouched;decide) (by decide)).trans env.route,(regs 8).trans env.index,(regs 12).trans env.leaf,
      (regs 3).trans env.parent,ro⟩
  let u:=LeafCall.finish t
  obtain ⟨last,up,args,wr⟩:=LeafCall.enter t ret r l (leafId p l) (treeId p l) pre
  have same (q:Word) (ne:q≠sp+80#64):u.getMem q=t.getMem q:=by rw [show u.getMem q=_ from wr q,if_neg ne]
  have frame (q:Word) (hq:free q):u.getMem q=s.getMem q:=(same q hq.2.2).trans (narrow q hq.1 hq.2.1)
  have short (q:Word) (h:q.toNat<2^21):free q:=by
    have ne (o:Word) (hi:(sp+o).toNat≥2^21):q≠sp+o:=by intro ee;rw [ee] at h;omega
    exact ⟨⟨.inl (by change q.toNat<14679536;omega),.inl (by omega)⟩,ne _ (by decide),ne _ (by decide)⟩
  refine ⟨n+22,c+25,u,by change n+22≤96+909*z.len;change n≤74+909*z.len at sn;omega,by change c+25≤108+939*z.len;change c≤83+939*z.len at sc;omega,body.trans last,⟨up,args,?_,MaterialFrame.material (fun q b=>frame q (short q b)) r m env.material,?_,frame,?_,?_⟩⟩
  · exact ro.preserve (fun q hi=>same q (by intro eq;rw [eq] at hi;contradiction))
  · intro j hj
    apply Eq.trans _ (bytes j.val hj)
    unfold MachineState.getByte;rw [same];intro eq
    have matching:=congrArg BitVec.toNat eq;have inside:=j.isLt
    rw [alignToDword_toNat,BitVec.toNat_add,show DigitInput.digitsBase.toNat=14679809 from rfl,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at matching
    change _=14679744 at matching;omega
  · exact ⟨(same _ (by decide)).trans (by rw [mem _ (by unfold RankCall.untouched;decide)];exact if_pos rfl),by rw [show u.getMem _=_ from wr _,if_pos rfl]⟩
  · intro k o save ne
    cases k <;>simp [LeafHash.slot] at save
    all_goals first|contradiction|exact regs 1|exact regs 2|exact regs 3|exact regs 4|exact regs 5|exact regs 6|exact regs 7|exact regs 8|exact regs 9|exact regs 10|exact regs 11|exact regs 12
#print axioms call
end ShrincsGolfCandidate.Caps2833.Verify.AfterRank
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffe70#64
abbrev savedRA : Word := sp+392
def epilogue (s : MachineState) := b1a5c (b1a2c s)
def upper (raw : BitVec 256) : Word :=
  (Projection.residue (Projection.wordAt raw 2) (Projection.wordAt raw 3) <<< 48) |||
  (Projection.wordAt raw 1 &&& 0xffffffffffff#64)

theorem upper_eq (raw : BitVec 256) :
    (upper raw).toNat=(Logical.project 112 raw)/2^64 := by
  let y:=Projection.wordAt raw 1 &&& 0xffffffffffff#64
  let q:=Projection.residue (Projection.wordAt raw 2) (Projection.wordAt raw 3)
  have ys : y.toNat=(Projection.wordAt raw 1).toNat%2^48 := bv_and_mask_toNat _ 48 (by decide)
  have qs : q.toNat=(raw.toNat/2^128)%36079:=(Projection.residue_value _ _).trans (by rw [Projection.high_halves])
  have ofNat_eq (x : Word) : BitVec.ofNat 64 x.toNat=x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.isLt]
  have low : y.toNat<2^48 := by rw [ys];omega
  have high : q.toNat*2^48<2^64 := by rw [qs];omega
  have split:=bv_or_shift_eq_add (a:=y.toNat) (b:=q.toNat) (k:=48) low (by decide) high
  simp only [ofNat_eq] at split
  change ((q <<< 48)|||y).toNat=_
  rw [BitVec.or_comm,split,BitVec.toNat_ofNat,ys,qs]
  simp only [Logical.project,Projection.wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  norm_num;omega

theorem equal_key (raw : BitVec 256) (pk : PublicKey) :
   ((pk.extractLsb' 0 64=Projection.wordAt raw 0) ∧ (pk.extractLsb' 64 64=upper raw)) ↔
   BitVec.ofNat 128 (Logical.project 112 raw)=pk := by
  have bound:=Logical.project_lt 112 raw
  have pkl:=pk.isLt
  have lo : (Projection.wordAt raw 0).toNat=Logical.project 112 raw%2^64:=by
    simp only [Projection.wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Logical.project]
    norm_num;omega
  constructor
  · intro ⟨e0,e1⟩
    have low:=congrArg BitVec.toNat e0
    have high:=congrArg BitVec.toNat e1
    rw [lo] at low;rw [upper_eq] at high
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at *
    norm_num at *;omega
  · intro e;rw [←e]
    constructor <;> apply BitVec.eq_of_toNat_eq
    · rw [lo];simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_zero];omega
    · rw [upper_eq];simp only [BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow];omega

theorem ret_spec (s : MachineState) (pc : s.pc=0x1a2c#64) (ss : s.getReg .x2=sp)
    (link : s.getMem savedRA=0x1018#64) :
    Steps verifyImage s 16 16 (epilogue s) ∧ (epilogue s).pc=0x1018#64 ∧
    (epilogue s).getReg .x10=s.getReg .x8 ∧ (epilogue s).getReg .x2=0xe00000#64 := by
  let t:=b1a2c s
  have tsp:t.getReg .x2=sp:=ss
  have stem:=b1a2c_steps s pc (by simp [Result.obligs,b1a2cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide)
  have fin:=b1a5c_steps t rfl (by simp [Result.obligs,b1a5cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,tsp,sp] <;> decide)
  have ra:t.getReg .x1=s.getMem savedRA:=by change s.getMem (s.getReg .x2+392#64)=_;rw [ss];rfl
  have ret:(b1a5c t).pc=(t.getReg .x1 &&& 0xfffffffffffffffe#64):=rfl
  have stack:(b1a5c t).getReg .x2=t.getReg .x2+400#64:=rfl
  rw [ra,link] at ret;rw [tsp] at stack
  exact ⟨stem.trans fin,ret,rfl,stack⟩

theorem reject (s : MachineState) (pc : s.pc=0x1a2c#64) (ss : s.getReg .x2=sp)
    (link : s.getMem savedRA=0x1018#64) (flag : s.getReg .x8≠0#64) (fuel : Nat) :
    Riscv.execute verifyImage (fuel+18) s=pure
      {exit:=.failure,state:=Entry.halt (epilogue s),cycles:=18,compressions:=0} := by
  obtain ⟨steps,ret,result,_⟩:=ret_spec s pc ss link
  change s.getReg .x8 ≠ 0 at flag
  rw [show fuel+18=(fuel+2)+16 by omega,steps.execute,Entry.from_halt _ ret,result,if_neg flag]
  simp [Execution.charge] <;>rfl

#print axioms upper_eq
#print axioms equal_key
#print axioms reject
end ShrincsGolfCandidate.Caps2833.Verify.Terminal
end
