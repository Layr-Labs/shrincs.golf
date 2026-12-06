import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafArgs
import ShrincsGolfCandidate.Caps2833.Signer.HeapLayout
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSpills
import ShrincsGolfCandidate.Caps2833.PacketArith
import ShrincsGolfCandidate.Caps2833.Signer.TreeBlocksG

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev sp:Word:=0xdffd90#64
structure Input (s:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word) : Prop where
  stack : s.getReg .x2=sp
  idx : s.getReg .x10=.ofNat 64 (Heap.leaf r k.val lf)
  multiplier : s.getReg .x27=0x1800000000#64
  pool : s.getReg .x9=0x20000#64
  shape : s.getReg .x11=if leafRoute r k.val lf then 1#64 else 0#64
  layer : s.getReg .x8=.ofNat 64 k.val
  leaf : s.getReg .x21=.ofNat 64 lf
  treeId : s.getReg .x19=.ofNat 64 tree
  which : s.getReg .x15=sel

private theorem scale (i:Fin 2048) : rv64_mulhu ((BitVec.ofNat 64 i.val)<<<32) 0x1800000000#64+0x20000#64=arena i.val:=by
  have sm:=i.isLt
  have hi:((BitVec.ofNat 64 i.val)<<<32).toNat=i.val*2^32:=by
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega:i.val<2^64),Nat.mod_eq_of_lt (by omega:i.val*2^32<2^64)]
  have scale:(rv64_mulhu ((BitVec.ofNat 64 i.val)<<<32) 0x1800000000#64).toNat=24*i.val:=by
    rw [PacketArith.mulhu_nat,hi]
    change i.val*2^32*103079215104 / 2^64 = 24*i.val
    rw [show i.val*2^32*103079215104=(24*i.val)*2^64 by omega];omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,scale]
  change (24*i.val+131072)%2^64=(131072+24*i.val)%2^64
  rw [Nat.add_comm]

theorem call (s:MachineState) (pc:s.pc=0x15ec#64) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (env:Input s r k lf tree sel) (idx:Heap.leaf r k.val lf<2048) :
    let t:=b15ec s
    Steps signImage s 12 15 t ∧ t.pc=0x2298#64 ∧ t.getReg .x1=0x161c#64 ∧
    SignLeaf.LeafCall.Arguments t (leafRoute r k.val lf) k lf tree sel ∧ t.getReg .x18=arena (Heap.leaf r k.val lf) ∧
    t.getReg .x26=sel ∧ (∀x,t.getMem x=s.getMem x) ∧
    RegsPreserved [.x1,.x10,.x12,.x13,.x14,.x16,.x17,.x18,.x26] s t:=by
  have addr:(b15ec s).getReg .x18=arena (Heap.leaf r k.val lf):=by
    change rv64_mulhu (s.getReg .x10<<<32) (s.getReg .x27)+s.getReg .x9=_
    rw [env.idx,env.multiplier,env.pool];exact scale ⟨_,idx⟩
  have obj:(b15ec s).getReg .x10=SignLeaf.LeafHash.result:=by change s.getReg .x2+56#64=_;rw [env.stack];rfl
  exact ⟨b15ec_steps s pc (by trivial),rfl,rfl,⟨env.stack,obj,env.shape,env.layer,env.leaf,env.treeId,env.which,rfl⟩,
    addr,env.which,fun _=>rfl,SymState.regsPreserved (st:=b15ecSym.res.st) (by decide +kernel) s _⟩

#check call
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def away (p:Word) (a:Word) := a≠p ∧ a≠p+8 ∧ a≠p+16

theorem incr_leaf (j:Fin 1024) : ((BitVec.ofNat 64 j.val).truncate 32+1#32).signExtend 64=BitVec.ofNat 64 (j.val+1):=by decide +revert +kernel

#check incr_leaf
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Roster (s:MachineState) (r:Bool) (k:Fin 4) (j tree:Nat) (sel:Word) : Prop where
  stack : s.getReg .x2=sp
  multiplier : s.getReg .x27=0x1800000000#64
  pool : s.getReg .x9=0x20000#64
  layer : s.getReg .x8=.ofNat 64 k.val
  leaf : s.getReg .x21=.ofNat 64 j
  treeId : s.getReg .x19=.ofNat 64 tree
  which : s.getReg .x26=sel
  count : s.getReg .x24=.ofNat 64 (leafCount r k.val)
  split : s.getReg .x23=123#64
  high : s.getReg .x25=3#64
  depth : s.getReg .x22=.ofNat 64 (height r k.val)
  root : s.getReg .x20=0xdffef8#64
  bias : k.val≠3 → s.getMem (sp+8#64)=.ofNat 64 (2^height r k.val)
  routeWord : k.val≠3 → s.getMem (sp+16#64)=if r then 1#64 else 0#64

theorem Roster.keep {s t:MachineState} {r:Bool} {k:Fin 4} {j tree:Nat} {sel:Word}
    (ro:Roster s r k j tree sel) (regs:RegsPreserved [.x10,.x11,.x15] s t) (mem:∀a,t.getMem a=s.getMem a):
    Roster t r k j tree sel:=
  ⟨(regs _ (by decide)).trans ro.stack,(regs _ (by decide)).trans ro.multiplier,
   (regs _ (by decide)).trans ro.pool,(regs _ (by decide)).trans ro.layer,(regs _ (by decide)).trans ro.leaf,
   (regs _ (by decide)).trans ro.treeId,(regs _ (by decide)).trans ro.which,(regs _ (by decide)).trans ro.count,
   (regs _ (by decide)).trans ro.split,(regs _ (by decide)).trans ro.high,(regs _ (by decide)).trans ro.depth,(regs _ (by decide)).trans ro.root,fun h=>(mem _).trans (ro.bias h),fun h=>(mem _).trans (ro.routeWord h)⟩

abbrev lower (s:MachineState):=b15e4 (b1640 (b163c s))
abbrev forkTop (s:MachineState):=b1660 (b1650 (b163c s))
def select (s:MachineState) (k:Fin 4) (j:Nat):=if k.val=3 then if j<124 then b1664 (forkTop s) else b166c (forkTop s) else lower s

private theorem ktest (k:Fin 4): (BitVec.ofNat 64 k.val==3#64)=decide (k.val=3):=by decide +revert +kernel

theorem lower_route (s:MachineState) (p:s.pc=0x163c#64) (r:Bool) (k:Fin 4) (j tree:Nat) (sel:Word)
    (ro:Roster s r k j tree sel) (non:k.val≠3) :
    let t:=lower s
    Steps signImage s 6 6 t ∧ t.pc=0x15ec#64 ∧ Input t r k j tree sel ∧
    Roster t r k j tree sel ∧ (∀a,t.getMem a=s.getMem a) :=by
  let a:=b163c s;let b:=b1640 a
  have cmp:(s.getReg .x8==s.getReg .x25)=false:=by rw [ro.layer,ro.high,ktest,decide_eq_false non]
  have aa:a.pc=0x1640#64:=by change (if s.getReg .x8==s.getReg .x25 then 0x1650#64 else _)=_;rw [cmp];rfl
  have bb:b.pc=0x15e4#64:=by
    change (if s.getReg .x8 != s.getReg .x25 then 0x15e4#64 else _)=_
    simp only [bne,cmp,Bool.not_false,if_true]
  have one:=b163c_steps s p (by trivial)
  have two:=b1640_steps a aa (by simp [Result.obligs,b1640Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,show a.getReg .x2=sp from ro.stack,sp] <;>decide)
  have three:=b15e4_steps b bb (by simp [Result.obligs,b15e4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,show b.getReg .x2=sp from ro.stack,sp] <;>decide)
  have mem(x:Word):(lower s).getMem x=s.getMem x:=rfl
  have keep:RegsPreserved [.x10,.x11,.x15] s (lower s):=by
    intro q nq
    have m:RegsPreserved [.x10,.x11,.x15] a b:=SymState.regsPreserved (st:=b1640Sym.res.st) (by decide +kernel) a _
    exact (SymState.regsPreserved (st:=b15e4Sym.res.st) (by decide +kernel) b _ q nq).trans ((m q nq).trans (SymState.regsPreserved (st:=b163cSym.res.st) (by decide +kernel) s _ q nq))
  have rr:=ro.keep keep mem
  have pos:(lower s).getReg .x10=.ofNat 64 (Heap.leaf r k.val j):=by
    change s.getMem (s.getReg .x2+8#64)+s.getReg .x21=_
    rw [ro.stack,ro.bias non,ro.leaf,Heap.leaf,if_neg non,BitVec.ofNat_add]
  have rt:(lower s).getReg .x11=if leafRoute r k.val j then 1#64 else 0#64:=by
    change s.getMem (s.getReg .x2+16#64)=_
    rw [ro.stack,ro.routeWord non,leafRoute,if_neg non]
  exact ⟨(one.trans two).trans three,rfl,⟨rr.stack,pos,rr.multiplier,rr.pool,rt,rr.layer,rr.leaf,rr.treeId,ro.which⟩,rr,mem⟩

#check lower_route
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem selector (j:Fin 318) :
 (if (BitVec.ofNat 64 j.val).ult 124#64 then 1#64 else 0#64) ^^^ 1#64=(if 124≤j.val then 1#64 else 0#64) ∧
 (123#64).ult (BitVec.ofNat 64 j.val)=decide (124≤j.val) ∧
 (j.val<124 → (BitVec.ofNat 64 j.val ||| 512#64)=BitVec.ofNat 64 (512+j.val)) ∧
 (124≤j.val → (BitVec.ofNat 64 j.val+194#64)=BitVec.ofNat 64 (256+j.val-62)):=by decide +revert +kernel

theorem top_route (s:MachineState) (p:s.pc=0x163c#64) (r:Bool) (k:Fin 4) (j:Fin 318) (tree:Nat) (sel:Word)
    (ro:Roster s r k j.val tree sel) (top:k.val=3) :
    let t:=select s k j
    Steps signImage s 8 8 t ∧ t.pc=0x15ec#64 ∧ Input t r k j tree sel ∧
    Roster t r k j tree sel ∧ (∀a,t.getMem a=s.getMem a) :=by
  let a:=b163c s;let b:=b1650 a;let u:=forkTop s
  have cmp:s.getReg .x8=s.getReg .x25:=by rw [ro.layer,top,ro.high]
  have aa:a.pc=0x1650#64:=by change (if s.getReg .x8==s.getReg .x25 then _ else _)=_;rw [cmp];simp [E.eval]
  have bb:b.pc=0x1660#64:=by change (if s.getReg .x8 != s.getReg .x25 then _ else _)=_;rw [cmp];simp [E.eval]
  have bc:u.pc=(if j.val<124 then 0x1664#64 else 0x166c#64):=by
    change (if (s.getReg .x23).ult (s.getReg .x21) then 0x166c#64 else 0x1664#64)=_
    rw [ro.split,ro.leaf,(selector j).2.1];by_cases lo:j.val<124 <;>simp [lo,show (124≤j.val) ↔ ¬j.val<124 from Nat.not_lt.symm]
  have front:=((b163c_steps s p (by trivial)).trans (b1650_steps a aa (by trivial))).trans (b1660_steps b bb (by trivial))
  have bit:u.getReg .x11=if leafRoute r k.val j.val then 1#64 else 0#64:=by
    change (if (s.getReg .x21).ult 124#64 then 1#64 else 0#64) ^^^ 1#64=_
    rw [ro.leaf,(selector j).1,leafRoute,if_pos top];simp
  have regs:RegsPreserved [.x10,.x11,.x15] s u:=by
    intro q h
    have x:RegsPreserved [.x10,.x11,.x15] s a:=SymState.regsPreserved (st:=b163cSym.res.st) (by decide +kernel) s _
    have y:RegsPreserved [.x10,.x11,.x15] a b:=SymState.regsPreserved (st:=b1650Sym.res.st) (by decide +kernel) a _
    have z:RegsPreserved [.x10,.x11,.x15] b u:=SymState.regsPreserved (st:=b1660Sym.res.st) (by decide +kernel) b _
    exact (z q h).trans ((y q h).trans (x q h))
  by_cases lo:j.val<124
  · rw [select,if_pos top,if_pos lo]
    have stop:=b1664_steps u (by simpa only [if_pos lo] using bc) (by trivial)
    have mem(q:Word):(b1664 u).getMem q=s.getMem q:=rfl
    have rr:=ro.keep (fun q h=>(SymState.regsPreserved (st:=b1664Sym.res.st) (by decide +kernel) u _ q h).trans (regs q h)) mem
    have idx:(b1664 u).getReg .x10=.ofNat 64 (Heap.leaf r k.val j.val):=by
      change s.getReg .x21 ||| 512#64=_;rw [ro.leaf,(selector j).2.2.1 lo,Heap.leaf,if_pos top,if_pos lo]
    exact ⟨front.trans stop,rfl,⟨rr.stack,idx,rr.multiplier,rr.pool,bit,rr.layer,rr.leaf,rr.treeId,ro.which⟩,rr,mem⟩
  · rw [select,if_pos top,if_neg lo]
    have stop:=b166c_steps u (by simpa only [if_neg lo] using bc) (by trivial)
    have mem(q:Word):(b166c u).getMem q=s.getMem q:=rfl
    have rr:=ro.keep (fun q h=>(SymState.regsPreserved (st:=b166cSym.res.st) (by decide +kernel) u _ q h).trans (regs q h)) mem
    have idx:(b166c u).getReg .x10=.ofNat 64 (Heap.leaf r k.val j.val):=by
      change s.getReg .x21+194#64=_;rw [ro.leaf,(selector j).2.2.2 (Nat.le_of_not_gt lo),Heap.leaf,if_pos top,if_neg lo]
    exact ⟨front.trans stop,rfl,⟨rr.stack,idx,rr.multiplier,rr.pool,bit,rr.layer,rr.leaf,rr.treeId,ro.which⟩,rr,mem⟩

#check top_route
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem write_steps (s:MachineState) (p:s.pc=0x161c#64) (dest:Fin 2048) (stack:s.getReg .x2=sp) (ptr:s.getReg .x18=arena dest):
    Steps signImage s 8 8 (b161c s):=by
  let a:=arena dest
  have ds:s.getReg .x18=a:=ptr
  have v0:accessValid a 8=true:=by
    have q:= (span dest 0).1
    change accessValid (a+0#64) 8=true at q
    rwa [BitVec.add_zero] at q
  have v1:accessValid (a+8#64) 8=true:=(span dest 1).1
  have v2:accessValid (a+16#64) 8=true:=(span dest 2).1
  have x1:(a+8#64).toNat<0x30000:=(span dest 1).2
  have x2:(a+16#64).toNat<0x30000:=(span dest 2).2
  have ne (v w:Word) (lo:v.toNat<0x30000) (hi:0xdffdc8≤w.toNat):v≠w:=by intro e;rw [e] at lo;omega
  apply b161c_steps s p
  simp only [Result.obligs,b161cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack,ds,sp,BitVec.add_zero]
  exact ⟨v0,(ne _ _ x2 (by decide)).symm,(ne _ _ x1 (by decide)).symm,by decide,v1,(ne _ _ x2 (by decide)).symm,by decide,v2,by decide⟩

#check write_steps
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem deposit (s:MachineState) (p:s.pc=0x161c#64) (dest:Fin 2048) (j:Fin 1024) (n:Nat) (hn:n≤1024)
    (raw:Dig) (stack:s.getReg .x2=sp) (ptr:s.getReg .x18=arena dest)
    (index:s.getReg .x21=.ofNat 64 j.val) (count:s.getReg .x24=.ofNat 64 n)
    (answer:(s.getMem 0xdffdc8#64,s.getMem 0xdffdd0#64,s.getMem 0xdffdd8#64)=triple 48 raw) :
    let t:=b161c s
    Steps signImage s 8 8 t ∧ t.pc=(if j.val+1=n then 0x1674#64 else 0x163c#64) ∧
    t.getReg .x21=.ofNat 64 (j.val+1) ∧ has t dest raw ∧
    (∀a,away (arena dest) a→t.getMem a=s.getMem a) ∧ RegsPreserved [.x10,.x21] s t :=by
  let t:=b161c s
  let a:=arena dest
  have ds:s.getReg .x18=a:=ptr
  have step:=write_steps s p dest stack ptr
  have words (x:Word) : t.getMem x=(if x=a then s.getMem 0xdffdc8#64 else if x=a+8#64 then s.getMem 0xdffdd0#64 else if x=a+16#64 then s.getMem 0xdffdd8#64 else s.getMem x):=by
    change memEval s b161cSym.res.st.mem x=_
    simp [b161cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,stack,ds,sp]
  have ix:t.getReg .x21=.ofNat 64 (j.val+1):=by change ((s.getReg .x21).truncate 32+1#32).signExtend 64=_;rw [index,incr_leaf]
  refine ⟨step,?_,ix,?_,?_,SymState.regsPreserved (st:=b161cSym.res.st) (by decide +kernel) s _⟩
  · change (if s.getReg .x24==((s.getReg .x21).truncate 32+1#32).signExtend 64 then 0x1674#64 else 0x163c#64)=_
    rw [count,index,incr_leaf]
    by_cases same:j.val+1=n
    · simp [same]
    · have diff:BitVec.ofNat 64 n≠BitVec.ofNat 64 (j.val+1):=by
        intro eq;have ex:=congrArg BitVec.toNat eq;have js:=j.isLt;simp only [BitVec.toNat_ofNat] at ex;omega
      rw [beq_eq_false_iff_ne.mpr diff,if_neg same];rfl
  · change (t.getMem a,t.getMem (a+8#64),t.getMem (a+16#64))=_
    rw [words,words,words];simpa using answer
  · intro q nq
    change q≠a ∧ q≠a+8#64 ∧ q≠a+16#64 at nq
    rw [words,if_neg nq.1,if_neg nq.2.1,if_neg nq.2.2]

#check deposit
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end
