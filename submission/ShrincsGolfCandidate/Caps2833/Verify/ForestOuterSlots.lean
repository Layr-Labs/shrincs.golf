import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.F5_2871.Machine.Rv
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Verify.Chain

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
open Forest.Physical Forest.Physical.Outer
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 1024
abbrev word (n:Nat):Word:=BitVec.ofNat 64 n
abbrev height (r:Bool):Nat:=3+r.toNat
def sourceIndex (j:Fin 4):Fin 172:=⟨fi (49+j.val),by fin_cases j <;>decide⟩
def openWord (r:Bool) (m:Wire.Material) (j:Fin 4):Nat:=Forest.openAt (forestNodes r m) (49+j.val)
def address (j:Fin 4):Word:=word (0x190000+24*(49+j.val))
def top (j:Fin 4):Bool:=decide (0<j.val)
theorem wire_index (r:Bool) (m:Wire.Material) (j:Fin 4) (good:j.val<height r):
    openWord r m j=m.nodes (sourceIndex j):=by
  have b:49+j.val<52+r.toNat:=by unfold height at good;omega
  unfold openWord Forest.openAt;rw [dif_pos b]
  exact Wire.atN_fin m.nodes (sourceIndex j)
theorem layout : ∀r (j:Fin 4), j.val<height r →
    Wire.RV.slot r (sourceIndex j).val=0x190000+24*(49+j.val) ∧
    Wire.RV.shift r (sourceIndex j).val=(if top j then 13 else 14) ∧
    (top j=true → Wire.nodeFactor (sourceIndex j).val=1):=by decide +kernel
private theorem middle (x:Nat) (k:Nat) (hk:k=13 ∨ k=14):
    x/2^64%2^48+(x/2^112%2^k)*2^48=x/2^64%2^(48+k):=by
  obtain rfl|rfl:=hk <;>norm_num <;>omega
private theorem high (x:Nat) (k:Nat) (hk:k=13 ∨ k=14):
    x/2^112/2^k=x/2^(112+k):=by rw [Nat.div_div_eq_div_mul, Nat.pow_add]
theorem sibling (s:MachineState) (r:Bool) (m:Wire.Material) (j:Fin 4) (good:j.val<height r)
    (wire:Wire.RV.outputAt s r m) (valid:Wire.Valid r m):
    let x:=openWord r m j;let a:=address j
    s.getMem a=nodeLo x ∧ s.getMem (a+8#64)=mid x (top j) ∧ s.getMem (a+16#64)=hp x (top j) ∧ (top j=true→x<2^128):=by
  obtain ⟨addr,k,small⟩:=layout r j good
  obtain ⟨v0,v1,v2⟩:=wire.1 (sourceIndex j)
  let n:=m.nodes (sourceIndex j)
  rw [wire_index r m j good]
  change s.getMem (word _) =_ at v0
  unfold Wire.RV.atWord at v1 v2
  rw [addr] at v0 v1 v2
  have a8:BitVec.ofNat 64 (0x190000+24*(49+j.val)+8)=address j+8#64:=by fin_cases j <;>rfl
  have a16:BitVec.ofNat 64 (0x190000+24*(49+j.val)+16)=address j+16#64:=by fin_cases j <;>rfl
  rw [a8,k] at v1
  rw [a16,k] at v2
  refine ⟨v0,?_,?_,?_⟩
  · apply v1.trans
    cases t:top j <;>simp only [t,mid,Bool.false_eq_true,if_false,if_true]
    · exact congrArg word (middle n 14 (.inr rfl))
    · exact congrArg word (middle n 13 (.inl rfl))
  · apply v2.trans
    cases t:top j <;>simp only [t,hp,Bool.false_eq_true,if_false,if_true]
    · exact congrArg word (high n 14 (.inr rfl))
    · exact congrArg word (high n 13 (.inl rfl))
  · intro flag
    have low:=valid.1 (sourceIndex j)
    rw [small flag] at low
    apply lt_trans low
    decide
#print axioms sibling
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 600000
def slotAddr (j shift base:Word):Word:=rv64_mulhu ((j+49#64)<<<32) shift +base
def idx (u j:Nat):Nat:=u>>>j
def level (r:Bool) (j:Fin 4):Nat:=height r-1-j.val
def tag (r:Bool) (u:Nat) (j:Fin 4):Nat:=20+256*level r j+4096*(idx u j.val/2)
def shifted (u k:Word):Word:=(BinOp.w .srl).eval u k

theorem slot_addr : ∀j:Fin 4,slotAddr (word j.val) 0x1800000000#64 0x190000#64=address j ∧
  accessValid (address j) 8=true ∧ accessValid (address j+8#64) 8=true ∧ accessValid (address j+16#64) 8=true:=by decide +kernel
theorem owner_bits : ∀u:Fin 16,∀j:Fin 4,
    let base:=((.ofNat 32 u.val):BitVec 32).signExtend 64
    shifted base (word j.val)=word (idx u.val j.val) ∧
      (((word (idx u.val j.val) &&& 1#64)==0#64)=decide (idx u.val j.val%2=0)):=by decide +kernel

theorem header : ∀r (u:Fin 16) (j:Fin 4),j.val<height r →
    let L:=(BinOp.w .add).eval (word (height r)) (word (2^64-(j.val+1)))
    L=word (level r j) ∧
     (((BinOp.w .srl).eval (word (idx u.val j.val)) 1#64)<<<12) + ((L<<<32)>>>24) +20#64=word (tag r u.val j) ∧
     (word j.val ≠ 0#64)=(top j=true) ∧ (level r j=0→top j=true) ∧
     (word (level r j)=0#64 ↔ level r j=0):=by decide +kernel

theorem next_words : ∀r (i j:Fin 4),i.val+1=j.val→j.val<height r→
  word i.val+1#64=word j.val ∧ word (2^64-(i.val+1))+0xffffffffffffffff#64=word (2^64-(j.val+1)) ∧
  (word j.val).toNat<(word (height r)).toNat ∧ ((.ofNat 32 (height r)):BitVec 32).zeroExtend 64=word (height r):=by decide +kernel
theorem last_words : ∀r (j:Fin 4),j.val<height r→level r j=0→
   (((.ofNat 32 (height r)):BitVec 32).zeroExtend 64).toNat≤(word j.val+1#64).toNat:=by decide +kernel
#print axioms header
#print axioms owner_bits
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Fixed (s:MachineState) (d:Forest.Decoded) (m:Wire.Material):Prop where
 stack:s.getReg .x2=forestSp
 row:s.getReg .x9=0x1b00d8#64
 factor:s.getReg .x13=22193#64
 count:s.getWord32 0x1b0000#64=.ofNat 32 (height d.route)
 owner:s.getWord32 0x1b0004#64=.ofNat 32 d.owner
 ownerBound:d.owner<16
 loc:s.getMem 0x1b00d8#64=word (Address.flat d.position)
 dst:s.getMem forestSp=0x1080#64
 ra:s.getMem 0xdffff8#64=0x100c#64
 slots:∀j:Fin 4,j.val<height d.route →
   let x:=openWord d.route m j;let a:=address j
   s.getMem a=nodeLo x ∧ s.getMem (a+8#64)=mid x (top j) ∧ s.getMem (a+16#64)=hp x (top j) ∧ (top j=true→x<2^128)

def Saved (s t:MachineState):Prop:=∀k,k∈[Reg.x2,.x9,.x13]→t.getReg k=s.getReg k
def preserved (a:Word):Prop:=∀rng∈lastRanges,a.toNat<rng.1 ∨ rng.2≤a.toNat
private theorem retained (j:Fin 4):preserved (address j) ∧ preserved (address j+8#64) ∧ preserved (address j+16#64):=by
  fin_cases j <;>simp [preserved,lastRanges,address,word] <;>decide
theorem Fixed.keep {s t:MachineState} {d:Forest.Decoded} {m:Wire.Material} (env:Fixed s d m) (regs:Saved s t)
    (mem:MemEqOutside lastRanges s t):Fixed t d m:=by
  have P (a:Word) (h:preserved a):t.getMem a=s.getMem a:=mem a h
  have get (a:Word) (h:preserved (alignToDword a)):t.getWord32 a=s.getWord32 a:=by
    unfold MachineState.getWord32
    rw [P _ h]
  refine ⟨(regs _ (by decide)).trans env.stack,(regs _ (by decide)).trans env.row,(regs _ (by decide)).trans env.factor,
    (get _ (by simp [preserved,lastRanges] <;>decide)).trans env.count,(get _ (by simp [preserved,lastRanges] <;>decide)).trans env.owner,env.ownerBound,
    (P _ (by simp [preserved,lastRanges] <;>decide)).trans env.loc,(P _ (by simp [preserved,lastRanges] <;>decide)).trans env.dst,
    (P _ (by simp [preserved,lastRanges] <;>decide)).trans env.ra,?_⟩
  intro j good
  obtain ⟨l,middle,h,fit⟩:=env.slots j good
  have k:=retained j
  exact ⟨(P _ k.1).trans l,(P _ k.2.1).trans middle,(P _ k.2.2).trans h,fit⟩

structure Current (s:MachineState) (j:Fin 4) (cur:Nat):Prop where
 lo:s.getReg .x16=nodeLo cur
 middle:s.getReg .x14=mid cur (top j)
 high:s.getReg .x15=hp cur (top j)
 bound:top j=true→cur<2^128

structure Cursor (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (j:Fin 4) (cur:Nat):Prop extends Fixed s d m, Current s j cur where
 pc:s.pc=0x300c#64
 phase:s.getReg .x6=word j.val
 index:s.getReg .x7=word j.val
 hh:s.getReg .x10=word (height d.route)
 neg:s.getReg .x28=word (2^64-(j.val+1))
 pos:s.getReg .x17=0x1b0000#64
 scale:s.getReg .x29=0x1800000000#64
 opens:s.getReg .x30=0x190000#64
 divisor:s.getReg .x31=36079#64

structure Returned (s t:MachineState) (ans:BitVec 256):Prop where
 pc:t.pc=0x100c#64
 link:t.getReg .x1=0x100c#64
 stack:t.getReg .x2=0xe00000#64
 ok:t.getReg .x10=0#64
 memory:MemEqOutside lastRanges s t
 raw:∀i:Fin 4,t.getMem (.ofNat 64 (0x1080+8*i.val))=ans.extractLsb' (64*i.val) 64

#print axioms Fixed.keep
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev fetch (s:MachineState):=b3010 (b300c s)
structure PairRead (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (j:Fin 4):Prop where
 pc:s.pc=(if idx d.owner j.val%2=0 then 0x3038#64 else 0x3048#64)
 loc:s.getReg .x21=word (idx d.owner j.val)
 lo:s.getReg .x18=nodeLo (openWord d.route m j)
 middle:s.getReg .x12=mid (openWord d.route m j) (top j)
 high:s.getReg .x11=hp (openWord d.route m j) (top j)

private theorem access (s:MachineState) (j:Fin 4) (ix:s.getReg .x7=word j.val) (scale:s.getReg .x29=0x1800000000#64) (base:s.getReg .x30=0x190000#64):
    b3010Sym.res.obligs s:=by
  fin_cases j <;>simp [Result.obligs,b3010Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ix,scale,base,word] <;>decide +kernel

theorem read (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (j:Fin 4) (cur:Nat)
    (env:Cursor s d m j cur) (good:j.val<height d.route):
    Steps verifyImage s 11 14 (fetch s) ∧ PairRead (fetch s) d m j ∧
       RegsPreserved [.x5,.x11,.x12,.x18,.x21] s (fetch s) ∧ (∀q,(fetch s).getMem q=s.getMem q):=by
  let a:=b300c s
  have load:=b300c_steps s env.pc (by rw [env.row];decide)
  have pc:a.pc=0x3010#64:=by change s.pc+4=_;rw [env.pc];rfl
  have owner:a.getReg .x5=(BitVec.ofNat 32 d.owner).signExtend 64:=by
    change (s.getWord32 (s.getReg .x9+signExtend12 3884#12)).signExtend 64=_
    rw [env.row];exact congrArg (BitVec.signExtend 64) env.owner
  have aidx:a.getReg .x7=word j.val:=env.index
  have ascale:a.getReg .x29=0x1800000000#64:=env.scale
  have abase:a.getReg .x30=0x190000#64:=env.opens
  have ar (q:Word):a.getMem q=s.getMem q:=rfl
  have addr:slotAddr (a.getReg .x7) (a.getReg .x29) (a.getReg .x30)=address j:=by rw [aidx,ascale,abase];exact (slot_addr j).1
  obtain ⟨l,middle,h,_⟩:=env.slots j good
  have loc:(fetch s).getReg .x21=word (idx d.owner j.val):=by
    change shifted (a.getReg .x5) (a.getReg .x6)=_;rw [owner,show a.getReg .x6=_ from env.phase]
    exact (owner_bits ⟨d.owner,env.ownerBound⟩ j).1
  have act:(fetch s).pc=(if idx d.owner j.val%2=0 then 0x3038#64 else 0x3048#64):=by
    change (if !(((fetch s).getReg .x21 &&& 1#64)==0#64) then 0x3048#64 else 0x3038#64)=_
    rw [loc,(owner_bits ⟨d.owner,env.ownerBound⟩ j).2];by_cases even:idx d.owner j.val%2=0 <;>simp [even]
  have observed (t:MachineState):
    let addr:=slotAddr (t.getReg .x7) (t.getReg .x29) (t.getReg .x30)
    (b3010 t).getReg .x18=t.getMem addr ∧ (b3010 t).getReg .x12=t.getMem (addr+8#64) ∧ (b3010 t).getReg .x11=t.getMem (addr+16#64):=by exact ⟨rfl,rfl,rfl⟩
  obtain ⟨o0,o1,o2⟩:=observed a
  rw [addr] at o0 o1 o2
  have regs:RegsPreserved [.x5,.x11,.x12,.x18,.x21] s (fetch s):=by intro k nk;cases k <;>first|rfl|exact False.elim (nk (by decide))
  exact ⟨load.trans (b3010_steps a pc (access a j aidx ascale abase)),⟨act,loc,o0.trans (ar _|>.trans l),o1.trans (ar _|>.trans middle),o2.trans (ar _|>.trans h)⟩,regs,fun _=>rfl⟩
#print axioms read
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def sides (u:Nat) (j:Fin 4) (x y:Nat):Nat×Nat:=if idx u j.val%2=0 then (x,y) else (y,x)
structure Control (s:MachineState) (d:Forest.Decoded) (j:Fin 4):Prop where
 phase:s.getReg .x6=word j.val
 index:s.getReg .x7=word j.val
 neg:s.getReg .x28=word (2^64-(j.val+1))
 pos:s.getReg .x17=0x1b0000#64
 scale:s.getReg .x29=0x1800000000#64
 opens:s.getReg .x30=0x190000#64
 divisor:s.getReg .x31=36079#64

structure Prepared (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (j:Fin 4) (cur:Nat):Prop extends Fixed s d m, Control s d j where
 pc:s.pc=0x307c#64
 depth:s.getReg .x8=word (level d.route j)
 input:let v:=sides d.owner j cur (openWord d.route m j)
       Input s (Address.flat d.position) (tag d.route d.owner j) v.1 v.2 (top j)
 room:let v:=sides d.owner j cur (openWord d.route m j)
      top j=true→v.1<2^128 ∧ v.2<2^128

abbrev orient (s:MachineState) (even:Bool):=if even then b3038 s else b3048 s
private theorem choose (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (j:Fin 4) (cur:Nat) (read:PairRead s d m j)
    (current:Current s j cur):
    let pair:=sides d.owner j cur (openWord d.route m j); let ok:=decide (idx d.owner j.val%2=0);let t:=orient s ok
    Steps verifyImage s (if ok then 4 else 6) (if ok then 4 else 6) t ∧ t.pc=0x3060#64 ∧
    t.getReg .x20=nodeLo pair.1 ∧ t.getReg .x5=mid pair.1 (top j) ∧ t.getReg .x19=hp pair.1 (top j) ∧
    t.getReg .x18=nodeLo pair.2 ∧ t.getReg .x12=mid pair.2 (top j) ∧ t.getReg .x11=hp pair.2 (top j):=by
  by_cases even:idx d.owner j.val%2=0
  · simp only [sides,even,if_true,decide_true,orient]
    exact ⟨b3038_steps s (by simpa only [if_pos even] using read.pc) (by trivial),rfl,current.lo,current.middle,current.high,read.lo,read.middle,read.high⟩
  · simp only [sides,even,if_false,decide_false,orient,Bool.false_eq_true]
    exact ⟨b3048_steps s (by simpa only [if_neg even] using read.pc) (by trivial),rfl,read.lo,read.middle,read.high,current.lo,current.middle,current.high⟩

private theorem tag_result (t:MachineState) (d:Forest.Decoded) (j:Fin 4) (good:j.val<height d.route)
    (u:d.owner<16) (loc:t.getReg .x21=word (idx d.owner j.val)) (hh:t.getReg .x10=word (height d.route))
    (neg:t.getReg .x28=word (2^64-(j.val+1))):
    (b3060 t).getReg .x8=word (level d.route j) ∧ (b3060 t).getReg .x10=word (tag d.route d.owner j):=by
  have cmp:=header d.route ⟨d.owner,u⟩ j good
  simp only [b3060,b3060Sym.res,Result.toState_getReg,RegFile.get,E.eval,loc,hh,neg]
  exact ⟨cmp.1,cmp.2.1⟩

private theorem orient_keeps (s:MachineState) (ok:Bool) (k:Reg) (h:k∉[Reg.x5,.x11,.x12,.x18,.x19,.x20]):
    (orient s ok).getReg k=s.getReg k:=by cases ok <;>cases k <;>first|rfl|exact False.elim (h (by decide))
def K:List Reg:=[.x2,.x6,.x7,.x9,.x13,.x17,.x28,.x29,.x30,.x31]
private theorem kept : ∀k:Reg,k∈K→ k∉[Reg.x5,.x11,.x12,.x18,.x19,.x20] ∧ k∉[Reg.x5,.x11,.x12,.x18,.x21]:=by decide +kernel
private theorem final_keep (s:MachineState) (k:Reg) (h:k∈K):(b3060 s).getReg k=s.getReg k:=by cases k <;>simp [K] at h <;>rfl
private theorem scalar_keep : ∀k:Reg,k∈[Reg.x10,.x28]→ k∉[Reg.x5,.x11,.x12,.x18,.x19,.x20] ∧ k∉[Reg.x5,.x11,.x12,.x18,.x21]:=by decide +kernel
private theorem fixed_keep : ∀k:Reg,k∈[Reg.x2,.x9,.x13]→k∈K:=by decide +kernel
theorem prepare (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (j:Fin 4) (cur:Nat)
    (env:Cursor s d m j cur) (good:j.val<height d.route):
    ∃n c u,n≤24 ∧ c≤27 ∧ Steps verifyImage s n c u ∧ Prepared u d m j cur ∧ (∀q,u.getMem q=s.getMem q):=by
  let a:=fetch s;let ok:=decide (idx d.owner j.val%2=0);let t:=orient a ok;let u:=b3060 t
  let pair:=sides d.owner j cur (openWord d.route m j)
  obtain ⟨step,sib,rega,mem⟩:=read s d m j cur env good
  have current:Current a j cur:=⟨(rega _ (by decide)).trans env.lo,(rega _ (by decide)).trans env.middle,(rega _ (by decide)).trans env.high,env.bound⟩
  obtain ⟨side,tail,x0,x1,x2,y0,y1,y2⟩:=choose a d m j cur sib current
  have keepT:=orient_keeps a ok
  have keep (k:Reg) (h:k∈K):u.getReg k=s.getReg k:=(final_keep t k h).trans ((keepT k (kept k h).1).trans (rega k (kept k h).2))
  have ram (q:Word):u.getMem q=s.getMem q:=by
    change t.getMem q=_;change (orient a ok).getMem q=_;cases ok <;>exact mem q
  have fixed:=env.toFixed.keep (fun k hk=>keep k (fixed_keep k hk)) (fun q _=>ram q)
  have scalar (k:Reg) (h:k∈[Reg.x10,.x28]):t.getReg k=s.getReg k:=by
    exact (keepT k (scalar_keep k h).1).trans (rega k (scalar_keep k h).2)
  obtain ⟨depth,tagged⟩:=tag_result t d j good env.ownerBound ((keepT _ (by decide)).trans sib.loc) ((scalar _ (by decide)).trans env.hh) ((scalar _ (by decide)).trans env.neg)
  have ctl:Control u d j:=⟨(keep _ (by decide)).trans env.phase,(keep _ (by decide)).trans env.index,(keep _ (by decide)).trans env.neg,
    (keep _ (by decide)).trans env.pos,(keep _ (by decide)).trans env.scale,(keep _ (by decide)).trans env.opens,(keep _ (by decide)).trans env.divisor⟩
  have input:Input u (Address.flat d.position) (tag d.route d.owner j) pair.1 pair.2 (top j):=
    ⟨fixed.row,fixed.loc,tagged,x0,x1,x2,y0,y1,y2,by rw [ctl.index];exact (header d.route ⟨d.owner,env.ownerBound⟩ j good).2.2.1⟩
  have bounds:top j=true→pair.1<2^128 ∧ pair.2<2^128:=by
    intro ht
    have a:=env.bound ht;have b:=(env.slots j good).2.2.2 ht
    unfold pair sides;split
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  have cost: (if ok then 4 else 6)≤6:=by cases ok <;>decide
  exact ⟨_,_,u,by change 11+(if ok then 4 else 6)+7≤24;omega,by change 14+(if ok then 4 else 6)+7≤27;omega,
     (step.trans side).trans (b3060_steps t tail (by trivial)),⟨fixed,ctl,rfl,depth,input,bounds⟩,ram⟩
#print axioms prepare
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev reply (s:MachineState) (top:Bool) (x:Dig):=writeHash (dstState s top) x
abbrev clob:List Reg:=[.x5,.x10,.x11,.x12,.x19]
structure Raw (s:MachineState) (x:Dig):Prop where
 a:s.getMem 0xdfff38#64=wordAt x 0
 b:s.getMem 0xdfff40#64=wordAt x 1
 c:s.getMem 0xdfff48#64=wordAt x 2
 d:s.getMem 0xdfff50#64=wordAt x 3

theorem hash_frame (s:MachineState) (sp:s.getReg .x2=forestSp) (b:Bool) (x:Dig):
  let t:=reply s b x
  t.pc=0x30d8#64 ∧ RegsPreserved clob s t ∧ MemEqOutside lastRanges s t ∧ Raw t x:=by
  have dst:(dstState s b).getReg .x12=0xdfff38#64:=by
    cases b <;>change s.getReg .x2+0xa8#64=_ <;>rw [sp] <;>rfl
  have raw:=writeHash_getMem_words (dstState s b) x
  rw [dst] at raw
  have pc:(reply s b x).pc=0x30d8#64:=by apply (writeHash_pc _ _).trans;cases b <;>rfl
  refine ⟨pc,?_,?_,⟨raw.1,raw.2.1,raw.2.2.1,raw.2.2.2⟩⟩
  · cases b with
    | true=>exact final_regs s x
    | false=>
      have first:RegsPreserved clob s (baseState s):=SymState.regsPreserved (st:=baseSym.res.st) (by decide) s _
      have last:RegsPreserved clob (baseState s) (dstState s false):=SymState.regsPreserved (st:=setupSym.res.st) (by decide) _ _
      intro k no;exact (writeHash_getReg _ _ _).trans ((last k no).trans (first k no))
  · have small:MemEqOutside lastHashRanges s (reply s b x):=by
      cases b with
      | true=>exact final_frame s sp x
      | false=>
        have base:MemEqOutside lastHashRanges s (baseState s):=stack_frame s baseSym.res.st _ _ sp _ _ (by decide +kernel)
        apply base.trans
        intro a arg
        have out:=arg (0xdfff38,0xdfff98) (by simp [lastHashRanges])
        change (reply s false x).getMem a=(dstState s false).getMem a
        apply writeHash_getMem_ne
        all_goals rw [dst];intro eq;rw [eq] at out;norm_num at out
    apply small.mono
    intro a h; simp [lastRanges,lastHashRanges] at h ⊢;omega

structure Words (s:MachineState) (x:Dig):Prop where
 a:s.getReg .x10=wordAt x 0
 b:s.getReg .x11=wordAt x 1
 c:s.getReg .x12=wordAt x 2
 d:s.getReg .x5=wordAt x 3

theorem receive (s:MachineState) (pc:s.pc=0x30d8#64) (sp:s.getReg .x2=forestSp) (level:s.getReg .x8≠0#64)
    (x:Dig) (raw:Raw s x):
  let t:=ClaimExit.lastState s
  Steps verifyImage s 9 9 t ∧ t.pc=0x30fc#64 ∧ Words t x ∧ RegsPreserved [.x5,.x10,.x11,.x12] s t ∧ MemEqOutside lastRanges s t:=by
  have a:=symRun_sound ClaimExit.lastSym ClaimExit.lastCode s pc (stackValid_sound s _ sp _ (by decide +kernel))
  have b:(ClaimExit.lastState s).pc=0x30fc#64:=by
    change (if s.getReg .x8==0#64 then _ else _)=_;rw [show (s.getReg .x8==0#64)=false from Bool.eq_false_iff.mpr (fun x=>level (eq_of_beq x))];rfl
  have words:Words (ClaimExit.lastState s) x:=by
    constructor <;>simp only [ClaimExit.lastState,ClaimExit.lastSym.res,Result.toState_getReg,RegFile.get,E.eval,Addr.eval,BinOp.eval,sp,forestSp] <;>
      first|exact raw.a|exact raw.b|exact raw.c|exact raw.d
  have frame:MemEqOutside [(0xdffeb8,0xdffed8)] s (ClaimExit.lastState s):=stack_frame s ClaimExit.lastSym.res.st _ _ sp _ _ (by decide +kernel)
  exact ⟨a,b,words,SymState.regsPreserved (st:=ClaimExit.lastSym.res.st) (by decide) s _,
    frame.mono (by intro a h; simp [lastRanges] at h ⊢;omega)⟩

theorem project_run (s:MachineState) (pc:s.pc=0x30fc#64) (x:Dig) (input:Words s x)
   (base:s.getReg .x31=36079#64) (factor:s.getReg .x13=22193#64):
  let u:=b30fc s
  Steps verifyImage s 13 25 u ∧ u.pc=0x2ff8#64 ∧ u.getReg .x16=nodeLo (Forest.project true x) ∧
     u.getReg .x14=mid (Forest.project true x) true ∧ u.getReg .x15=hp (Forest.project true x) true ∧
     RegsPreserved [.x11,.x12,.x14,.x15,.x16] s u ∧ (∀q,u.getMem q=s.getMem q):=by
  obtain ⟨xl,xm,xh⟩:=projected_merkle x
  have raw (s:MachineState):
    let q:=rv64_remu (((rv64_remu (s.getReg .x5) (s.getReg .x31))*s.getReg .x13)+rv64_remu (s.getReg .x12) (s.getReg .x31)) (s.getReg .x31)
    (b30fc s).getReg .x16=s.getReg .x10 ∧
    (b30fc s).getReg .x14=((q<<<51)>>>3) ||| (((s.getReg .x11)<<<16)>>>16) ∧ (b30fc s).getReg .x15=q>>>13:=by exact ⟨rfl,rfl,rfl⟩
  obtain ⟨a,b,c⟩:=raw s
  rw [input.a] at a
  rw [input.b,input.c,input.d,base,factor,BitVec.add_comm,BitVec.or_comm] at b
  rw [input.c,input.d,base,factor,BitVec.add_comm] at c
  exact ⟨b30fc_steps s pc (by trivial),rfl,a.trans xl,b.trans xm,c.trans xh,SymState.regsPreserved (st:=b30fcSym.res.st) (by decide) s _,fun _=>rfl⟩
#print axioms hash_frame
#print axioms receive
#print axioms project_run
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev loaded (s:MachineState):=(s.setReg .x10 ((s.getWord32 0x1b0000#64).zeroExtend 64)).setPC 0x2ffc#64
abbrev advance (s:MachineState):=ClaimExit.heightState (loaded s)
abbrev hold (s t:MachineState):=∀k,k∈K→t.getReg k=s.getReg k
private theorem control_subset : ∀k:Reg,k∈[Reg.x2,.x9,.x13]→k∈K:=by decide +kernel
theorem Control.keep {s t:MachineState} {d:Forest.Decoded} {j:Fin 4} (env:Control s d j) (kr:hold s t):Control t d j:=
  ⟨(kr _ (by decide)).trans env.phase,(kr _ (by decide)).trans env.index,(kr _ (by decide)).trans env.neg,
   (kr _ (by decide)).trans env.pos,(kr _ (by decide)).trans env.scale,(kr _ (by decide)).trans env.opens,(kr _ (by decide)).trans env.divisor⟩
theorem fixed_transfer {s t:MachineState} {d:Forest.Decoded} {m:Wire.Material} (env:Fixed s d m) (kr:hold s t)
    (fr:MemEqOutside lastRanges s t):Fixed t d m:=env.keep (fun k hk=>kr k (control_subset k hk)) fr
theorem proj_room (x:Dig):Forest.project true x<2^128:=by
  change x.toNat%2^112+2^112*(x.toNat/2^128%36079)<2^128
  have a:=Nat.mod_lt x.toNat (by decide:0<2^112)
  have b:=Nat.mod_lt (x.toNat/2^128) (by decide:0<36079)
  omega

theorem next (s:MachineState) (pc:s.pc=0x2ff8#64) (d:Forest.Decoded) (m:Wire.Material) (i j:Fin 4) (x:Dig)
    (eq:i.val+1=j.val) (good:j.val<height d.route) (fixed:Fixed s d m) (ctl:Control s d i)
    (lo:s.getReg .x16=nodeLo (Forest.project true x)) (md:s.getReg .x14=mid (Forest.project true x) true)
    (hi:s.getReg .x15=hp (Forest.project true x) true):
    Steps verifyImage s 5 5 (advance s) ∧ Cursor (advance s) d m j (Forest.project true x) ∧ (∀q,(advance s).getMem q=s.getMem q):=by
  let a:=loaded s
  obtain ⟨idx,neg,cmp,h⟩:=next_words d.route i j eq good
  have x10:a.getReg .x10=word (height d.route):=by change (s.getWord32 0x1b0000#64).zeroExtend 64=_;rw [fixed.count];exact h
  have rise:(advance s).getReg .x7=word j.val:=by change s.getReg .x7+1#64=_;rw [ctl.index,idx]
  have atPc:(advance s).pc=0x300c#64:=by
    change (if !BitVec.ult (s.getReg .x7+1#64) (a.getReg .x10) then _ else _)=_
    rw [ctl.index,idx,x10,show BitVec.ult (word j.val) (word (height d.route))=true from decide_eq_true cmp];rfl
  have up:=ClaimExit.limit_read s pc ctl.pos
  have block:=symRun_sound ClaimExit.heightSym ClaimExit.heightCode a (by rfl) (by trivial)
  have fix:=fixed.keep (t:=advance s) (by intro k hk;cases k <;>simp at hk <;>rfl) (fun _ _=>rfl)
  have mode:top j=true:=decide_eq_true (by omega)
  have marker:(advance s).getReg .x28=word (2^64-(j.val+1)):=by change s.getReg .x28+0xffffffffffffffff#64=_;rw [ctl.neg,neg]
  have index:(advance s).getReg .x6=word j.val:=by change s.getReg .x6+1#64=_;rw [ctl.phase,idx]
  have current:Current (advance s) j (Forest.project true x):=⟨lo,by rw [mode];exact md,by rw [mode];exact hi,fun _=>proj_room x⟩
  exact ⟨up.trans block,⟨fix,current,atPc,index,rise,x10,marker,ctl.pos,ctl.scale,ctl.opens,ctl.divisor⟩,fun _=>rfl⟩
#print axioms next
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def query (d:Forest.Decoded) (m:Wire.Material) (j:Fin 4) (cur:Nat):Query:=
  let pair:=sides d.owner j cur (openWord d.route m j)
  Forest.nodeQuery (Address.flat d.position) (tag d.route d.owner j) pair.1 pair.2 (top j)
private theorem keeps : ∀k:Reg,k∈K→(k∉clob ∧ k∉[Reg.x5,.x10,.x11,.x12] ∧ k∉[Reg.x11,.x12,.x14,.x15,.x16]):=by decide +kernel

theorem projected_next (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (i j:Fin 4) (cur:Nat)
    (env:Prepared s d m i cur) (good:i.val<height d.route) (eq:i.val+1=j.val) (succ:j.val<height d.route)
    (x:Dig):∃t,Steps verifyImage (reply s (top i) x) 27 39 t ∧ Cursor t d m j (Forest.project true x) ∧ MemEqOutside lastRanges s t:=by
  let a:=reply s (top i) x
  let b:=ClaimExit.lastState a
  let c:=b30fc b
  obtain ⟨pc,regA,memA,raw⟩:=hash_frame s env.stack (top i) x
  have dep:level d.route i≠0:=by unfold level;omega
  have flag:a.getReg .x8≠0#64:=by
    rw [show a.getReg .x8=s.getReg .x8 from regA _ (by decide),env.depth]
    exact fun e=>dep (((header d.route ⟨d.owner,env.ownerBound⟩ i good).2.2.2.2).mp e)
  obtain ⟨rec,br,words,regB,memB⟩:=receive a pc ((regA _ (by decide)).trans env.stack) flag x raw
  have regs2 (k:Reg) (h:k∈K):b.getReg k=s.getReg k:=(regB k (keeps k h).2.1).trans (regA k (keeps k h).1)
  obtain ⟨proj,loc,xl,xm,xh,regC,memC⟩:=project_run b br x words ((regs2 _ (by decide)).trans env.divisor) ((regs2 _ (by decide)).trans env.factor)
  have regs:hold s c:=fun k h=>(regC k (keeps k h).2.2).trans (regs2 k h)
  have mem:MemEqOutside lastRanges s c:=(memA.trans memB).trans (fun q _=>memC q)
  obtain ⟨last,done,unchanged⟩:=next c loc d m i j x eq succ (fixed_transfer env.toFixed regs mem) (env.toControl.keep regs) xl xm xh
  exact ⟨_,(rec.trans proj).trans last,done,mem.trans (fun q _=>unchanged q)⟩

theorem middle_round (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (i j:Fin 4) (cur:Nat)
    (env:Cursor s d m i cur) (good:i.val<height d.route) (eq:i.val+1=j.val) (succ:j.val<height d.route):
    SimRun verifyImage s (qQuery (query d m i cur)) 90
      (fun t ans fee=>Cursor t d m j (Forest.project true ans) ∧ MemEqOutside lastRanges s t ∧ fee.cycles≤235):=by
  obtain ⟨n,c,u,nl,cl,pre,args,unchanged⟩:=prepare s d m i cur env good
  let pair:=sides d.owner i cur (openWord d.route m i)
  have q:=Outer.run u args.pc args.stack (Address.flat d.position) (tag d.route d.owner i) pair.1 pair.2 (top i)
    (fun h=>(args.room h).1) (fun h=>(args.room h).2) args.input
  have answered:=q.then_steps_var (M:=27) (Q:=fun t ans fee=>Cursor t d m j (Forest.project true ans) ∧ MemEqOutside lastRanges u t ∧ fee.cycles≤208)
    (by intro a ans fee post _
        obtain ⟨rfl,rfl⟩:=post
        obtain ⟨t,op,done,stable⟩:=projected_next u d m i j cur args good eq succ ans
        exact ⟨27,39,t,le_rfl,op,done,stable,by cases top i <;>decide⟩)
  apply (SimRun.steps_then pre answered).conseq (by omega)
  rintro t ans fee ⟨paid,⟨done,mem,cost⟩,_,rfl⟩ _
  exact ⟨done,(show MemEqOutside lastRanges s u from fun q _=>unchanged q).trans mem,by change c+paid.cycles≤_;omega⟩

theorem last_round (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (i:Fin 4) (cur:Nat)
    (env:Cursor s d m i cur) (good:i.val<height d.route) (endAt:level d.route i=0):
    SimRun verifyImage s (qQuery (query d m i cur)) 90 (fun t ans fee=>Returned s t ans ∧ fee.cycles≤235):=by
  obtain ⟨n,c,u,nl,cl,pre,args,unchanged⟩:=prepare s d m i cur env good
  let pair:=sides d.owner i cur (openWord d.route m i)
  have flag:top i=true:=(header d.route ⟨d.owner,env.ownerBound⟩ i good).2.2.2.1 endAt
  have shape:Input u (Address.flat d.position) (tag d.route d.owner i) pair.1 pair.2 true:=by rw [←flag];exact args.input
  have limit:((u.getWord32 0x1b0000#64).zeroExtend 64).toNat≤(u.getReg .x7+1#64).toNat:=by
    rw [args.count,args.index];exact last_words _ _ good endAt
  have all:=Outer.finish u args.pc args.stack (Address.flat d.position) (tag d.route d.owner i) pair.1 pair.2 (args.room flag).1
     (args.room flag).2 shape (by rw [args.depth,endAt]) args.pos limit args.dst args.ra
  unfold query;rw [flag]
  apply (SimRun.steps_then pre all).conseq (by omega)
  rintro t ans fee ⟨paid,⟨pc,ra,sp,ok,mem,raw,rfl⟩,_,rfl⟩ _
  exact ⟨⟨pc,ra,sp,ok,(show MemEqOutside lastRanges s u from fun q _=>unchanged q).trans mem,raw⟩,by
     change c+(61+130)≤_;omega⟩
#print axioms middle_round
#print axioms last_round
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem middle_counted (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (i j:Fin 4) (cur:Nat)
    (env:Cursor s d m i cur) (good:i.val<height d.route) (eq:i.val+1=j.val) (succ:j.val<height d.route):
    SimRun verifyImage s (qQuery (query d m i cur)) 90
      (fun t ans fee=>Cursor t d m j (Forest.project true ans) ∧ MemEqOutside lastRanges s t ∧ fee.cycles≤235 ∧ 130≤fee.cycles ∧ fee.calls=1 ∧ fee.blocks=1):=by
  obtain ⟨n,c,u,nl,cl,pre,args,unchanged⟩:=prepare s d m i cur env good
  let pair:=sides d.owner i cur (openWord d.route m i)
  have q:=Outer.run u args.pc args.stack (Address.flat d.position) (tag d.route d.owner i) pair.1 pair.2 (top i)
    (fun h=>(args.room h).1) (fun h=>(args.room h).2) args.input
  have answered:=q.then_steps_var (M:=27) (Q:=fun t ans fee=>Cursor t d m j (Forest.project true ans) ∧ MemEqOutside lastRanges u t ∧ fee.cycles≤208 ∧ 130≤fee.cycles ∧ fee.calls=1 ∧ fee.blocks=1)
    (by intro a ans fee post _
        obtain ⟨rfl,rfl⟩:=post
        obtain ⟨t,op,done,stable⟩:=projected_next u d m i j cur args good eq succ ans
        exact ⟨27,39,t,le_rfl,op,done,stable,by cases top i <;>decide⟩)
  apply (SimRun.steps_then pre answered).conseq (by omega)
  rintro t ans fee ⟨paid,⟨done,mem,cost,low,calls,blocks⟩,_,rfl⟩ _
  exact ⟨done,(show MemEqOutside lastRanges s u from fun q _=>unchanged q).trans mem,by change c+paid.cycles≤_;omega,by change 130≤c+paid.cycles;omega,by change 0+paid.calls=1;simpa using calls,by change 0+paid.blocks=1;simpa using blocks⟩

theorem last_counted (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (i:Fin 4) (cur:Nat)
    (env:Cursor s d m i cur) (good:i.val<height d.route) (endAt:level d.route i=0):
    SimRun verifyImage s (qQuery (query d m i cur)) 90 (fun t ans fee=>Returned s t ans ∧ fee.cycles≤235 ∧ 130≤fee.cycles ∧ fee.calls=1 ∧ fee.blocks=1):=by
  obtain ⟨n,c,u,nl,cl,pre,args,unchanged⟩:=prepare s d m i cur env good
  let pair:=sides d.owner i cur (openWord d.route m i)
  have flag:top i=true:=(header d.route ⟨d.owner,env.ownerBound⟩ i good).2.2.2.1 endAt
  have shape:Input u (Address.flat d.position) (tag d.route d.owner i) pair.1 pair.2 true:=by rw [←flag];exact args.input
  have limit:((u.getWord32 0x1b0000#64).zeroExtend 64).toNat≤(u.getReg .x7+1#64).toNat:=by
    rw [args.count,args.index];exact last_words _ _ good endAt
  have all:=Outer.finish u args.pc args.stack (Address.flat d.position) (tag d.route d.owner i) pair.1 pair.2 (args.room flag).1
     (args.room flag).2 shape (by rw [args.depth,endAt]) args.pos limit args.dst args.ra
  unfold query;rw [flag]
  apply (SimRun.steps_then pre all).conseq (by omega)
  rintro t ans fee ⟨paid,⟨pc,ra,sp,ok,mem,raw,rfl⟩,_,rfl⟩ _
  exact ⟨⟨pc,ra,sp,ok,(show MemEqOutside lastRanges s u from fun q _=>unchanged q).trans mem,raw⟩,by
     change c+(61+130)≤_;omega,by change 130≤c+(61+130);omega,rfl,rfl⟩
#print axioms middle_counted
#print axioms last_counted
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833 Block
open Forest.Physical Forest.Physical.Outer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
abbrev boot (s:MachineState):=b2fd4 (b2fd0 (b2fcc (b2fc8 s)))

theorem begin_loop (s:MachineState) (pc:s.pc=0x2fc8#64) (d:Forest.Decoded) (m:Wire.Material) (cur:Nat)
    (env:Fixed s d m) (node:Current s 0 cur):
    Steps verifyImage s 12 12 (boot s) ∧ Cursor (boot s) d m 0 cur ∧ (∀q,(boot s).getMem q=s.getMem q):=by
  let a:=b2fc8 s;let b:=b2fcc a;let c:=b2fd0 b
  have atA:a.pc=0x2fcc#64:=rfl
  have atB:b.pc=0x2fd0#64:=rfl
  have ptr:a.getReg .x17=0x1b0000#64:=rfl
  have num:b.getReg .x10=word (height d.route):=by
    change (s.getWord32 0x1b0000#64).signExtend 64=_
    rw [env.count];cases d.route <;>rfl
  have atC:c.pc=0x2fd4#64:=by
    change (if b.getReg .x10==0#64 then _ else _)=_
    rw [num];cases d.route <;>rfl
  have t0:=b2fc8_steps s pc (by trivial)
  have t1:=b2fcc_steps a atA (by rw [ptr];decide)
  have t2:=b2fd0_steps b atB (by trivial)
  have t3:=b2fd4_steps c atC (by trivial)
  have fixed:=env.keep (t:=boot s) (by intro k hk;cases k <;>simp at hk <;>rfl) (fun _ _=>rfl)
  exact ⟨((t0.trans t1).trans t2).trans t3,⟨fixed,⟨node.lo,node.middle,node.high,node.bound⟩,rfl,rfl,rfl,num,rfl,rfl,rfl,rfl,rfl⟩,fun _=>rfl⟩
#print axioms begin_loop
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
open Forest.Physical Forest.Physical.Outer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev program (d:Forest.Decoded) (m:Wire.Material) (j cur n:Nat):OracleComp HashSpec Dig:=
  Forest.finishM (fun q=>HashSpec.query q) d (Forest.openAt (forestNodes d.route m)) j (height d.route) cur n

private theorem unfold_round (d:Forest.Decoded) (m:Wire.Material) (i:Fin 4) (cur n:Nat):
    program d m i.val cur (n+1)=(qQuery (query d m i cur) >>= fun ans=>
    if level d.route i=0 then pure ans else program d m (i.val+1) (Forest.project true ans) n):=rfl

theorem loop (d:Forest.Decoded) (m:Wire.Material) (n:Nat) (s:MachineState) (i:Fin 4) (cur:Nat)
    (env:Cursor s d m i cur) (good:i.val<height d.route) (left:i.val+n=height d.route):
    SimRun verifyImage s (program d m i.val cur n) (90*n)
      (fun t ans fee=>Returned s t ans ∧ fee.cycles≤235*n):=by
  induction n generalizing s i cur with
  | zero=>omega
  | succ n ih=>
    rw [unfold_round]
    by_cases last:level d.route i=0
    · simp only [if_pos last,bind_pure]
      apply (last_round s d m i cur env good last).conseq (by omega)
      exact fun _ _ _ a _=>⟨a.1,by have b:=a.2;omega⟩
    · have h: i.val+1<height d.route:=by unfold level at last;omega
      have hh:height d.route≤4:=by cases d.route <;>decide
      let j:Fin 4:=⟨i.val+1,by omega⟩
      have join:=(middle_round s d m i j cur env good rfl h).bind
        (m₂:=90*n) (ideal₂:=fun ans=>program d m (i.val+1) (Forest.project true ans) n)
        (P₂:=fun t _ _ u ans fee=>Returned t u ans ∧ fee.cycles≤235*n)
        (by intro t ans fee post _
            exact ih t j (Forest.project true ans) post.1 h (by change (i.val+1)+n=_;omega))
      simp only [if_neg last]
      apply join.conseq (by omega)
      rintro u ans fee ⟨mid,_,a,b,earlier,_,⟨done,cost⟩,_,rfl⟩ _
      refine ⟨{ done with memory:=earlier.2.1.trans done.memory },?_⟩
      have first:=earlier.2.2
      change a.cycles+b.cycles≤_;omega

theorem run (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (cur:Nat)
    (pc:s.pc=0x2fc8#64) (sp:s.getReg .x2=forestSp) (row:s.getReg .x9=0x1b00d8#64) (factor:s.getReg .x13=22193#64)
    (hh:s.getWord32 0x1b0000#64=.ofNat 32 (height d.route))
    (ow:s.getWord32 0x1b0004#64=.ofNat 32 d.owner) (small:d.owner<16)
    (loc:s.getMem 0x1b00d8#64=word (Address.flat d.position)) (dst:s.getMem forestSp=0x1080#64)
    (ra:s.getMem 0xdffff8#64=0x100c#64) (wire:Wire.RV.outputAt s d.route m) (valid:Wire.Valid d.route m)
    (xl:s.getReg .x16=nodeLo cur) (xm:s.getReg .x14=mid cur false) (xh:s.getReg .x15=hp cur false):
    SimRun verifyImage s (program d m 0 cur (height d.route)) 372
      (fun t ans fee=>Returned s t ans ∧ fee.cycles≤952):=by
  have fixed:Fixed s d m:=⟨sp,row,factor,hh,ow,small,loc,dst,ra,fun j g=>sibling s _ m j g wire valid⟩
  have current:Current s 0 cur:=⟨xl,xm,xh,by intro ht;exact False.elim ((by decide : top 0≠true) ht)⟩
  obtain ⟨initial,beginAt,ram⟩:=begin_loop s pc d m cur fixed current
  have good:0<height d.route:=by cases d.route <;>decide
  have limit:height d.route≤4:=by cases d.route <;>decide
  apply (SimRun.steps_then initial (loop d m (height d.route) _ 0 cur beginAt good (Nat.zero_add _))).conseq (by omega)
  rintro t ans fee ⟨paid,⟨post,cap⟩,_,rfl⟩ _
  refine ⟨{post with memory:=(show MemEqOutside lastRanges s (boot s) from fun q _=>ram q).trans post.memory },?_⟩
  change 12+paid.cycles≤_;omega
#print axioms loop
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
open Forest.Physical Forest.Physical.Outer OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem count_form (d:Forest.Decoded) (m:Wire.Material) (i:Fin 4) (cur n:Nat):
    program d m i.val cur (n+1)=(qQuery (query d m i cur) >>= fun ans=>
    if level d.route i=0 then pure ans else program d m (i.val+1) (Forest.project true ans) n):=rfl

theorem loop_counted (d:Forest.Decoded) (m:Wire.Material) (n:Nat) (s:MachineState) (i:Fin 4) (cur:Nat)
    (env:Cursor s d m i cur) (good:i.val<height d.route) (left:i.val+n=height d.route):
    SimRun verifyImage s (program d m i.val cur n) (90*n)
      (fun t ans fee=>Returned s t ans ∧ fee.cycles≤235*n ∧ 130*n≤fee.cycles ∧ fee.calls=n ∧ fee.blocks=n):=by
  induction n generalizing s i cur with
  | zero=>omega
  | succ n ih=>
    rw [count_form]
    by_cases last:level d.route i=0
    · simp only [if_pos last,bind_pure]
      apply (last_counted s d m i cur env good last).conseq (by omega)
      have zero:n=0:=by unfold level at last;omega
      subst n
      exact fun _ _ _ a _=>a
    · have h: i.val+1<height d.route:=by unfold level at last;omega
      have hh:height d.route≤4:=by cases d.route <;>decide
      let j:Fin 4:=⟨i.val+1,by omega⟩
      have join:=(middle_counted s d m i j cur env good rfl h).bind
        (m₂:=90*n) (ideal₂:=fun ans=>program d m (i.val+1) (Forest.project true ans) n)
        (P₂:=fun t _ _ u ans fee=>Returned t u ans ∧ fee.cycles≤235*n ∧ 130*n≤fee.cycles ∧ fee.calls=n ∧ fee.blocks=n)
        (by intro t ans fee post _
            exact ih t j (Forest.project true ans) post.1 h (by change (i.val+1)+n=_;omega))
      simp only [if_neg last]
      apply join.conseq (by omega)
      rintro u ans fee ⟨mid,_,a,b,earlier,_,⟨done,cost,low,calls,blocks⟩,_,rfl⟩ _
      obtain ⟨mem,first,sl,ac,ab⟩:=earlier.2
      refine ⟨{ done with memory:=mem.trans done.memory },?_,?_,?_,?_⟩
      · change a.cycles+b.cycles≤_;omega
      · change _≤a.cycles+b.cycles;omega
      · change a.calls+b.calls=_;omega
      · change a.blocks+b.blocks=_;omega

theorem run_counted (s:MachineState) (d:Forest.Decoded) (m:Wire.Material) (cur:Nat)
    (pc:s.pc=0x2fc8#64) (sp:s.getReg .x2=forestSp) (row:s.getReg .x9=0x1b00d8#64) (factor:s.getReg .x13=22193#64)
    (hh:s.getWord32 0x1b0000#64=.ofNat 32 (height d.route))
    (ow:s.getWord32 0x1b0004#64=.ofNat 32 d.owner) (small:d.owner<16)
    (loc:s.getMem 0x1b00d8#64=word (Address.flat d.position)) (dst:s.getMem forestSp=0x1080#64)
    (ra:s.getMem 0xdffff8#64=0x100c#64) (wire:Wire.RV.outputAt s d.route m) (valid:Wire.Valid d.route m)
    (xl:s.getReg .x16=nodeLo cur) (xm:s.getReg .x14=mid cur false) (xh:s.getReg .x15=hp cur false):
    SimRun verifyImage s (program d m 0 cur (height d.route)) 372
      (fun t ans fee=>Returned s t ans ∧ fee.cycles≤952 ∧ fee.steps≤fee.cycles ∧ fee.calls=height d.route ∧ fee.blocks=height d.route):=by
  have fixed:Fixed s d m:=⟨sp,row,factor,hh,ow,small,loc,dst,ra,fun j g=>sibling s _ m j g wire valid⟩
  have current:Current s 0 cur:=⟨xl,xm,xh,by intro ht;exact False.elim ((by decide : top 0≠true) ht)⟩
  obtain ⟨initial,beginAt,ram⟩:=begin_loop s pc d m cur fixed current
  have good:0<height d.route:=by cases d.route <;>decide
  have limit:height d.route≤4:=by cases d.route <;>decide
  apply (SimRun.steps_then initial (loop_counted d m (height d.route) _ 0 cur beginAt good (Nat.zero_add _))).conseq (by omega)
  rintro t ans fee ⟨paid,⟨post,cap,low,calls,blocks⟩,fuel,rfl⟩ _
  refine ⟨{post with memory:=(show MemEqOutside lastRanges s (boot s) from fun q _=>ram q).trans post.memory },?_,?_,?_,?_⟩
  · change 12+paid.cycles≤_;omega
  · change 12+paid.steps≤12+paid.cycles;omega
  · change 0+paid.calls=_;simpa using calls
  · change 0+paid.blocks=_;simpa using blocks
#print axioms loop_counted
#print axioms run_counted
end ShrincsGolfCandidate.Caps2833.Verify.ForestOuter
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.MaterialFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 650000

def below (s t:MachineState) := ∀a:Word,a.toNat<2^21→t.getMem a=s.getMem a

theorem word {s t:MachineState} (eq:below s t) (addr val:Nat) (small:addr<2^21)
    (w:Wire.RV.atWord s addr val) : Wire.RV.atWord t addr val:=by
  change t.getMem (.ofNat 64 addr)=_
  rw [eq _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];exact small)]
  exact w

theorem within (r:Bool) (i:Fin 172) (o:Nat) (ho:o≤16) : Wire.RV.slot r i.val+o<2^21 :=by
  have:=i.isLt
  unfold Wire.RV.slot
  split
  · omega
  · split
    · omega
    · split
      · omega
      · omega

theorem material {s t:MachineState} (eq:below s t) (r:Bool) (m:Wire.Material)
    (previous:Wire.RV.outputAt s r m) : Wire.RV.outputAt t r m:=by
  constructor
  · intro i
    obtain ⟨a,b,c⟩:=previous.1 i
    exact ⟨word eq _ _ (by simpa only [Nat.add_zero] using within r i 0 (by decide)) a,
      word eq _ _ (within r i 8 (by decide)) b,word eq _ _ (within r i 16 (by decide)) c⟩
  · intro i
    obtain ⟨q0,q1,ctr⟩:=previous.2 i
    have := i.isLt
    exact ⟨word eq _ _ (by omega) q0,
      word eq _ _ (by omega) q1,word eq _ _ (by omega) ctr⟩

#check material
end ShrincsGolfCandidate.Caps2833.Verify.MaterialFrame
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.MaterialView
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def triple (s : MachineState) (a : Nat) : Word × Word × Word :=
  (s.getMem (.ofNat 64 a),s.getMem (.ofNat 64 (a+8)),s.getMem (.ofNat 64 (a+16)))
def splitMerkle (v : Nat) : Word×Word×Word := (.ofNat 64 v,.ofNat 64 (v/2^64%2^48),.ofNat 64 (v/2^112))
def chainAddr (r : Bool) (l : Fin 4) (j : Nat) := 0x11000+24*(chainBase r l+j)
def outerAddr (l : Fin 4) (j : Nat) := 0x11c00+24*(outerBase l+j)

private theorem ci_limits (r : Bool) (l : Fin 4) (j : Nat) (size:j<(params r l.val).len) :
    50≤ci r l j ∧ ci r l j<136 := by
  cases r <;>fin_cases l <;> simp [ci,chainBase,params] at * <;>omega

theorem chain (s : MachineState) (r : Bool) (m : Wire.Material) (l : Fin 4) (j : Nat)
    (size:j<(params r l.val).len) (loaded:Wire.RV.outputAt s r m) (valid:Wire.Valid r m) :
    let v:=((layerNodes r m l).chains[j]?).getD 0
    triple s (chainAddr r l j)=ChainModel.nodeOf v ∧ v<ChainSize := by
  have inside:ci r l j<172:=(locateChain r l j size).1
  let k : Fin 172:=⟨ci r l j,inside⟩
  let v:=m.nodes k
  have read : ((layerNodes r m l).chains[j]?).getD 0=v:=by
    simp [layerNodes,List.getElem?_eq_getElem,Wire.atN,size,inside,k,v]
  obtain ⟨low,high⟩:=ci_limits r l j size
  have whereAt:Wire.RV.slot r k.val=chainAddr r l j:=by
    change Wire.RV.slot r (ci r l j)=_
    unfold Wire.RV.slot
    rw [if_neg (Nat.not_lt.mpr low),if_pos high]
    unfold ci chainAddr
    omega
  have shift:Wire.RV.shift r k.val=1:=by simp [k,Wire.RV.shift,Nat.not_lt.mpr low,high]
  obtain ⟨w0,w1,w2⟩:=loaded.1 k
  rw [whereAt] at w0 w1 w2
  rw [shift] at w1 w2
  have bound:=valid.1 k
  have factor:Wire.nodeFactor k.val=2:=if_pos high
  rw [factor] at bound
  change _ ∧ _ 
  rw [read]
  refine ⟨?_,by exact bound⟩
  unfold triple ChainModel.nodeOf
  rw [w0,w1,w2]
  congr 2 <;>first | rfl | apply congrArg (BitVec.ofNat 64);change _=_
  all_goals dsimp only [v,k,Wire.nodeBase];omega

theorem outer_node (s : MachineState) (r : Bool) (m : Wire.Material) (l : Fin 4) (j : Nat)
    (size:j<(params r l.val).height-1) (loaded:Wire.RV.outputAt s r m) (valid:Wire.Valid r m) :
    let v:=((layerNodes r m l).outer[j]?).getD 0
    triple s (outerAddr l j)=splitMerkle v ∧ v<MerkleSize := by
  have inside:mi r l j<172:=(locateOuter r l j size).1
  let k : Fin 172:=⟨mi r l j,inside⟩
  let v:=m.nodes k
  have read : ((layerNodes r m l).outer[j]?).getD 0=v:=by
    simp [layerNodes,List.getElem?_eq_getElem,Wire.atN,size,inside,k,v]
  have bound:=valid.1 k
  have hi:k.val≥138+Wire.RV.routeN r:=by cases r <;>simp [k,mi,Wire.RV.routeN] <;>omega
  have high:k.val≥136:=by omega
  have whereAt:Wire.RV.slot r k.val=outerAddr l j:=by
    unfold Wire.RV.slot outerAddr
    simp only [if_neg (by omega : ¬k.val<50),if_neg (by omega : ¬k.val<136),if_neg (Nat.not_lt.mpr hi)]
    cases r <;> simp [k,mi,Wire.RV.routeN,Nat.add_assoc]
  have shift:Wire.RV.shift r k.val=0:=by
    simp [Wire.RV.shift,Nat.not_lt.mpr hi,show ¬k.val<136 by omega,show ¬k.val<50 by omega]
  have factor:Wire.nodeFactor k.val=1:=if_neg (Nat.not_lt.mpr high)
  rw [factor,Nat.one_mul] at bound
  obtain ⟨w0,w1,w2⟩:=loaded.1 k
  rw [whereAt] at w0 w1 w2
  rw [shift] at w1 w2
  change _ ∧ _
  rw [read]
  refine ⟨?_,bound⟩
  unfold triple splitMerkle
  rw [w0,w1,w2]
  simp only [v,Wire.nodeBase,pow_zero,Nat.mod_one,Nat.zero_mul,Nat.add_zero,Nat.div_one]

theorem metadata (s : MachineState) (r : Bool) (m : Wire.Material) (l : Fin 4)
    (loaded:Wire.RV.outputAt s r m) :
    let o:=layerNodes r m l
    Wire.RV.atWord s (0x11000+2976+16*l.val) o.quotient ∧
    Wire.RV.atWord s (0x11000+2984+16*l.val) (o.quotient/2^64) ∧
    Wire.RV.atWord s (0x11000+3040+8*l.val) o.counter := by
  have h:=loaded.2 (reverseFour l)
  have rev:3-(reverseFour l).val=l.val:=by have b:=l.isLt;simp [reverseFour];omega
  simpa only [rev,layerNodes] using h

#print axioms chain
#print axioms outer_node
end ShrincsGolfCandidate.Caps2833.Verify.MaterialView
end
