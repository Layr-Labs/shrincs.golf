import ShrincsGolfCandidate.Caps2833.KG.HeapState
import ShrincsGolfCandidate.Caps2833.KG.TreeBoot
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSpills
import ShrincsGolfCandidate.Caps2833.KG.CohortHeaderCode
import ShrincsGolfCandidate.Caps2833.KG.CohortTransfers
import ShrincsGolfCandidate.Caps2833.KG.Finish
import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain
import ShrincsGolfCandidate.Caps2833.Signer.Ordered

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.LeafCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

private theorem index_math : ∀ i:Fin 318, Heap.leaf i.val<2048 ∧
  BinOp.eval (.w .add) (BitVec.ofNat 64 i.val) 1#64=BitVec.ofNat 64 (i.val+1) ∧
  (BitVec.ofNat 64 (i.val+1) != 318#64)=decide (i.val+1≠318) :=by decide +kernel

theorem store (s : MachineState) (i : Fin 318) (raw:Logical.Dig) (pc:s.pc=0x1420#64)
    (c:Cursor s i.val) (pos:s.getReg .x23=arena (Heap.leaf i.val))
    (answer:(s.getMem 0xdfff28#64,s.getMem 0xdfff30#64,s.getMem 0xdfff38#64)=triple 48 raw) :
  let t:=b1420 s
  Steps keygenImage s 8 8 t ∧ t.pc=(if i.val+1=318 then 0x1440#64 else 0x13dc#64) ∧ Cursor t (i.val+1) ∧
      Heap.Write s t (Heap.leaf i.val) raw ∧ (∀ x,Heap.free (Heap.leaf i.val) x→t.getMem x=s.getMem x) :=by
  let p:=arena (Heap.leaf i.val)
  let t:=b1420 s
  have av (k:Fin 3):accessValid (p+BitVec.ofNat 64 (8*k.val)) 8=true ∧ (p+BitVec.ofNat 64 (8*k.val)).toNat<0x30000:=span ⟨_,(index_math i).1⟩ k
  have v0:accessValid p 8=true:=by simpa using (av 0).1
  have v1:accessValid (p+8#64) 8=true:=(av 1).1
  have v2:accessValid (p+16#64) 8=true:=(av 2).1
  have high (k:Fin 3): (p+BitVec.ofNat 64 (8*k.val)).toNat<0x30000:=(av k).2
  have h0:p.toNat<0x30000:=by simpa using high 0
  have h1:(p+8#64).toNat<0x30000:=high 1
  have h2:(p+16#64).toNat<0x30000:=high 2
  have neq (v w:Word) (lo:v.toNat<0x30000) (hi:0xdfff28≤w.toNat):v≠w:=by intro e;rw [e] at lo;omega
  have n0 : p+16#64≠0xdfff30#64:=neq _ _ h2 (by decide)
  have n1 : p+16#64≠0xdfff28#64:=neq _ _ h2 (by decide)
  have n2 : p+8#64≠0xdfff28#64:=neq _ _ h1 (by decide)
  have dst:s.getReg .x23=p:=pos
  have step:=b1420_steps s pc (by
    simp only [Result.obligs,b1420Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,c.stack,dst,sp,BitVec.add_zero]
    repeat' constructor
    all_goals first | exact v0 | exact v1 | exact v2 | exact n0 | exact n1 | exact n2 | exact Ne.symm n0 | exact Ne.symm n1 | exact Ne.symm n2 | decide)
  have words (x:Word) : t.getMem x=(if x=p then s.getMem 0xdfff28#64 else if x=p+8#64 then s.getMem 0xdfff30#64 else if x=p+16#64 then s.getMem 0xdfff38#64 else s.getMem x):=by
    change memEval s b1420Sym.res.st.mem x=_
    simp [b1420Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,c.stack,dst,sp]
  have others (x:Word) (h:Heap.free (Heap.leaf i.val) x) : t.getMem x=s.getMem x:=by
    have no0:x≠p:=by simpa [p] using h 0
    have no1:x≠p+8#64:=h 1
    have no2:x≠p+16#64:=h 2
    rw [words,if_neg no0,if_neg no1,if_neg no2]
  have idx:t.getReg .x21=BitVec.ofNat 64 (i.val+1):=by
    change BinOp.eval (.w .add) (s.getReg .x21) 1#64=_;rw [c.index];exact (index_math i).2.1
  refine ⟨step,?_,⟨idx,c.count,c.stride,c.pool,c.layer,c.tree,c.skip,c.stack⟩,⟨?_,fun x _ hx=>others x hx⟩,others⟩
  · change (if (BinOp.eval (.w .add) (s.getReg .x21) 1#64) != s.getReg .x22 then 0x13dc#64 else 0x1440#64)=_
    rw [c.index,c.count,(index_math i).2.1,(index_math i).2.2];by_cases endRow:i.val+1=318 <;> simp [endRow]
  · change (t.getMem p,t.getMem (p+8#64),t.getMem (p+16#64))=_
    rw [words,words,words];simpa using answer
#print axioms store
end ShrincsGolfCandidate.Caps2833.KG.LeafCaller
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.MergeBlock Signer.TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem low32 (i : Nat) (small : i<2^32) : ((BitVec.ofNat 64 i <<< 32) >>>32)=BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ _ (by decide)]
  simp [BitVec.toNat_ofNat];omega

private theorem addr (i : Nat) : BitVec.ofNat 64 i*24#64+0x20000#64=arena i := by
  rw [show 24#64=BitVec.ofNat 64 24 from rfl,show 0x20000#64=BitVec.ofNat 64 0x20000 from rfl,
    ←BitVec.ofNat_mul,←BitVec.ofNat_add]
  unfold arena
  apply congrArg (BitVec.ofNat 64)
  omega

abbrev leftAddr (s : MachineState) := ((s.getReg .x20 <<< 32) >>>32)*s.getReg .x16+s.getReg .x17
abbrev rightAddr (s : MachineState) := (((s.getReg .x20+1#64) <<< 32) >>>32)*s.getReg .x16+s.getReg .x17

private theorem addresses (s : MachineState) (idx : Fin 2047) (k : s.getReg .x20=BitVec.ofNat 64 idx.val)
    (stride : s.getReg .x16=24#64) (pool : s.getReg .x17=0x20000#64) :
    leftAddr s=arena idx.val ∧ rightAddr s=arena (idx.val+1) := by
  have sm:=idx.isLt
  have next:s.getReg .x20+1#64=BitVec.ofNat 64 (idx.val+1):=by rw [k,show 1#64=BitVec.ofNat 64 1 from rfl,←BitVec.ofNat_add]
  change _ ∧ (((s.getReg .x20+1#64) <<< 32) >>>32)*s.getReg .x16+s.getReg .x17=_
  rw [next,low32 _ (by omega),stride,pool,addr]
  unfold leftAddr
  rw [k,low32 _ (by omega),stride,pool,addr]
  trivial

structure Child (s : MachineState) (idx : Fin 2047) : Prop where
  ptr : s.getReg .x11=arena (idx.val+1)
  lo : s.getReg .x12=s.getMem (arena idx.val)
  middle : s.getReg .x5=s.getMem (arena idx.val+8)
  quotient : s.getReg .x10=s.getMem (arena idx.val+16)

theorem load (s : MachineState) (p : s.pc=0x1498#64) (idx : Fin 2047) (k : s.getReg .x20=BitVec.ofNat 64 idx.val)
    (stride : s.getReg .x16=24#64) (pool : s.getReg .x17=0x20000#64) :
    Steps keygenImage s 12 18 (b1498 s) ∧ (b1498 s).pc=0x14c8#64 ∧ Child (b1498 s) idx ∧
    (∀x,(b1498 s).getMem x=s.getMem x) := by
  obtain ⟨le,ri⟩:=addresses s idx k stride pool
  have hi:=idx.isLt
  have span:=Signer.TreeNodes.span (⟨idx.val,by omega⟩ : Fin 2048)
  have w0:accessValid (arena idx.val) 8=true:=by simpa using (span 0).1
  have w1:accessValid (arena idx.val+8#64) 8=true:=(span 1).1
  have w2:accessValid (arena idx.val+16#64) 8=true:=(span 2).1
  refine ⟨b1498_steps s p ?_,rfl,⟨ri,?_,?_,?_⟩,fun _=>rfl⟩
  · simp only [Result.obligs,b1498Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change _ 
    simp [leftAddr] at le
    simp [le,w0,w1,w2]
  · change s.getMem (leftAddr s)=_;rw [le];rfl
  · change s.getMem (leftAddr s+8#64)=_;rw [le];rfl
  · change s.getMem (leftAddr s+16#64)=_;rw [le];rfl

#print axioms load
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.DepositBlock Signer.TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev rootBuffer : Word := 0xdfffd8#64

def rawAt (s : MachineState) (p : Word) (raw : BitVec 256) : Prop :=
  s.getMem p=wordAt raw 0 ∧ s.getMem (p+8)=wordAt raw 1 ∧ s.getMem (p+16)=wordAt raw 2 ∧
  s.getMem (p+24)=wordAt raw 3

theorem raw_sha (s : MachineState) (raw : BitVec 256) (r : s.getReg .x12=dst) :
    rawAt (writeHash s raw) dst raw := by
  obtain ⟨a,b,c,d⟩:=writeHash_getMem_words s raw
  rw [r] at a b c d
  exact ⟨a,b,c,d⟩

theorem deposit (s : MachineState) (pc:s.pc=0x1518#64) (ss:s.getReg .x2=sp) (root:s.getReg .x19=rootBuffer)
    (idx : Fin 2048) (par:s.getReg .x30=BitVec.ofNat 64 idx.val)
    (stride:s.getReg .x16=24#64) (base:s.getReg .x17=0x20000#64)
    (raw : BitVec 256) (words:rawAt s dst raw) :
    Steps keygenImage s 12 15 (b1518 s) ∧ (b1518 s).pc=0x1548#64 ∧ (b1518 s).getReg .x10=arena idx.val ∧
    rawAt (b1518 s) rootBuffer raw ∧ (∀x, (∀i:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*i.val)) →
       (b1518 s).getMem x=s.getMem x) := by
  have small:=idx.isLt
  have lo : ((BitVec.ofNat 64 idx.val <<< 32) >>>32)=BitVec.ofNat 64 idx.val := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide)]
    simp only [BitVec.toNat_ofNat];omega
  have a : BitVec.ofNat 64 idx.val*24#64+0x20000#64=arena idx.val:=by
    rw [show 24#64=BitVec.ofNat 64 24 from rfl,show 0x20000#64=BitVec.ofNat 64 0x20000 from rfl,
      ←BitVec.ofNat_mul,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
  obtain ⟨v0,v1,v2,v3⟩:=words
  refine ⟨b1518_steps s pc ?_,rfl,?_,?_,?_⟩
  · simp [Result.obligs,b1518Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp,root,rootBuffer] <;> decide
  · change (((s.getReg .x30 <<< 32) >>>32)*s.getReg .x16+s.getReg .x17)=_
    rw [par,lo,stride,base,a]
  · exact ⟨by simpa [b1518,b1518Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v0,
      by simpa [b1518,b1518Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v1,
      by simpa [b1518,b1518Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v2,
      by simpa [b1518,b1518Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v3⟩
  · intro x outside
    change memEval s b1518Sym.res.st.mem x=_
    apply memEval_eq_of_ne
    intro e he
    simp only [b1518Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval,root]
    all_goals first | exact outside 0 | exact outside 1 | exact outside 2 | exact outside 3

#print axioms deposit
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.MergeBlock Signer.TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Request (s : MachineState) (header site left right : Nat) : Prop where
  tag : s.getMem src=BitVec.ofNat 64 header
  tree : s.getMem (src+8)=BitVec.ofNat 64 site
  leftLo : s.getMem (src+16)=BitVec.ofNat 64 left
  leftHi : s.getMem (src+24)=BitVec.ofNat 64 (left/2^64)
  rightLo : s.getMem (src+32)=BitVec.ofNat 64 right
  rightHi : s.getReg .x11=BitVec.ofNat 64 (right/2^64)

theorem prepare (s : MachineState) (pc : s.pc=0x14c8#64) (stack : s.getReg .x2=sp) (idx : Fin 2047)
    (hd tr : Nat) (left right : Logical.Dig) (ch : Child s idx)
    (tw : s.getReg .x21=BitVec.ofNat 64 hd) (ts : s.getReg .x18=BitVec.ofNat 64 tr)
    (a : has s idx.val left) (b : has s (idx.val+1) right) :
    Steps keygenImage s 12 12 (b14c8 s) ∧ (b14c8 s).pc=0x14f8#64 ∧
    Request (b14c8 s) hd tr (Logical.project 112 left) (Logical.project 112 right) := by
  obtain ⟨le,lh⟩:=nodeWords s idx.val left a
  obtain ⟨re,rh⟩:=nodeWords s (idx.val+1) right b
  have leftHigh : s.getMem (arena idx.val+16#64) <<< 48 ||| s.getMem (arena idx.val+8#64)= BitVec.ofNat 64 (Logical.project 112 left/18446744073709551616) := lh
  have rightHigh : s.getMem (arena (idx.val+1)+16#64) <<< 48 ||| s.getMem (arena (idx.val+1)+8#64)= BitVec.ofNat 64 (Logical.project 112 right/18446744073709551616) := rh
  have sm:=idx.isLt
  have span:=Signer.TreeNodes.span (⟨idx.val+1,by omega⟩ : Fin 2048)
  have w0:accessValid (arena (idx.val+1)) 8=true:=by simpa using (span 0).1
  have w1:accessValid (arena (idx.val+1)+8#64) 8=true:=(span 1).1
  have w2:accessValid (arena (idx.val+1)+16#64) 8=true:=(span 2).1
  refine ⟨b14c8_steps s pc ?_,rfl,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · simp [Result.obligs,b14c8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ch.ptr,stack,sp,w0,w1,w2] <;> decide
  all_goals simp (config := {decide := true}) [b14c8,Result.toState_getReg,Result.toState_getMem,b14c8Sym.res,
    memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,ch.ptr,ch.lo,ch.quotient,ch.middle,
    stack,sp,src,tw,ts,le,re,leftHigh,rightHigh]

theorem hash_pair (s : MachineState) (pc : s.pc=0x1498#64) (stack : s.getReg .x2=sp)
    (idx : Fin 2047) (k : s.getReg .x20=BitVec.ofNat 64 idx.val)
    (stride : s.getReg .x16=24#64) (pool : s.getReg .x17=0x20000#64)
    (l level j tree : Nat) (left right : Logical.Dig)
    (hd : s.getReg .x21=BitVec.ofNat 64 (32+256*l+4096*level+65536*j)) (site : s.getReg .x18=BitVec.ofNat 64 tree)
    (a : has s idx.val left) (b : has s (idx.val+1) right) :
    SimRun keygenImage s (qQuery (Logical.mergeQuery l level j tree (Logical.project 112 left) (Logical.project 112 right))) 32
      (fun t ans z=>t=writeHash (b14f8 (b14c8 (b1498 s))) ans ∧ t.pc=0x1518#64 ∧
      z=⟨32,37+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨front,enter,child,mem⟩:=load s pc idx k stride pool
  have al : has (b1498 s) idx.val left:=by simpa only [has,mem] using a
  have ar : has (b1498 s) (idx.val+1) right:=by simpa only [has,mem] using b
  obtain ⟨frame,reach,r⟩:=prepare (b1498 s) enter stack idx _ _ left right child hd site al ar
  have sha:=query (b14c8 (b1498 s)) reach stack l level j tree _ _ r.tag r.tree r.leftLo r.leftHi r.rightLo r.rightHi
  apply (SimRun.steps_then (front.trans frame) sha).conseq (by decide)
  rintro t ans z ⟨ca,⟨rfl,pos,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,pos,rfl⟩

#print axioms hash_pair
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.DepositBlock Signer.TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev placed (s : MachineState) := b1578 (b1548 s)

def checkOutside (i : Nat) (x : Word) : Prop := x≠arena i ∧ x≠arena i+8 ∧ x≠arena i+16

private theorem stages (s : MachineState) (x : Word) : (placed s).getMem x=
    (if x=s.getReg .x10+8 then (b1548 s).getReg .x11
     else if x=s.getReg .x10+16 then (b1548 s).getReg .x5
     else if x=s.getReg .x10 then (b1548 s).getReg .x12 else s.getMem x) := by
  have front:(b1548 s).getMem x=(if x=s.getReg .x10 then (b1548 s).getReg .x12 else s.getMem x):=by
    simp only [b1548,Result.toState_getReg,Result.toState_getMem,b1548Sym.res,RegFile.get,memEval,Addr.eval,E.eval,BitVec.add_zero]
  change (b1578 (b1548 s)).getMem x=_
  simp only [b1578,Result.toState_getMem,b1578Sym.res,memEval,Addr.eval,E.eval,front]
  have keep:(b1548 s).getReg .x10=s.getReg .x10:=rfl
  rw [keep]
  by_cases a:x=s.getReg .x10+16 <;> by_cases b:x=s.getReg .x10+8 <;> simp_all

private theorem mask_order (x y : Word) : rv64_remu (rv64_remu y 36079#64 * 22193#64 + rv64_remu x 36079#64) 36079#64=residue x y := by
  unfold residue;rw [BitVec.add_comm]

private theorem projected (s : MachineState) (raw : BitVec 256) (root:s.getReg .x19=rootBuffer)
    (hi:s.getReg .x6=36079#64) (mul:s.getReg .x7=22193#64) (words:rawAt s rootBuffer raw) :
    ((b1548 s).getReg .x12,(b1548 s).getReg .x11,(b1548 s).getReg .x5)=triple 48 raw := by
  obtain ⟨v0,v1,v2,v3⟩:=words
  change s.getMem (rootBuffer+8#64)=_ at v1
  change s.getMem (rootBuffer+16#64)=_ at v2
  change s.getMem (rootBuffer+24#64)=_ at v3
  simp only [b1548,Result.toState_getReg,b1548Sym.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,
     root,hi,mul,v0,v1,v2,v3,mask_order,triple]
  rfl

theorem place (s : MachineState) (pc:s.pc=0x1548#64) (idx : Fin 2048) (par:s.getReg .x10=arena idx.val)
    (root:s.getReg .x19=rootBuffer) (hi:s.getReg .x6=36079#64) (mul:s.getReg .x7=22193#64)
    (raw : BitVec 256) (words:rawAt s rootBuffer raw) :
    Steps keygenImage s 19 31 (placed s) ∧ has (placed s) idx.val raw ∧
    (∀x,checkOutside idx.val x→ (placed s).getMem x=s.getMem x) ∧
    (placed s).pc=(if s.getReg .x31+0xffffffffffffffff#64=0#64 then 0x1594#64 else 0x1498#64) ∧
    (placed s).getReg .x30=s.getReg .x30+1 ∧ (placed s).getReg .x20=s.getReg .x20+2 ∧
    (placed s).getReg .x21=s.getReg .x21+s.getReg .x28 := by
  have valid:∀k:Fin 3,accessValid (arena idx+BitVec.ofNat 64 (8*k.val)) 8=true:=fun k=>(span idx k).1
  have v0:accessValid (arena idx.val) 8=true:=by simpa using valid 0
  have v8:accessValid (arena idx.val+8#64) 8=true:=valid 1
  have v16:accessValid (arena idx.val+16#64) 8=true:=valid 2
  have p':(b1548 s).getReg .x10=arena idx:=par
  have first:=b1548_steps s pc (by simp [Result.obligs,b1548Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,root,rootBuffer,par,v0] <;> decide)
  have last:=b1578_steps (b1548 s) rfl (by simp [Result.obligs,b1578Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p',v8,v16])
  refine ⟨first.trans last,?_,?_,?_,rfl,rfl,rfl⟩
  · have H :∀x:Word, x≠x+8 ∧ x≠x+16 ∧ x+8≠x+16:=by
      intro x;constructor
      · intro e;have eq:=congrArg (·-x) e;simp at eq
      · constructor <;> intro e <;> have eq:=congrArg (·-x) e <;> simp at eq
    obtain ⟨a,b,c⟩:=H (arena idx.val)
    unfold has
    simpa only [stages,par,if_neg a,if_neg b,if_neg c,if_neg c.symm,if_pos rfl,if_true] using projected s raw root hi mul words
  · intro x outside
    simp only [stages,par,if_neg outside.1,if_neg outside.2.1,if_neg outside.2.2]
  · have q:(b1548 s).getReg .x31=s.getReg .x31:=rfl
    simp only [placed,b1578,Result.toState_pc,b1578Sym.res,E.eval,CmpOp.eval,BinOp.eval,q,beq_iff_eq]
    all_goals split <;> simp_all

#print axioms place
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.DepositBlock KG.MergeBlock Signer.TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev beforeHash (s : MachineState) := b14f8 (b14c8 (b1498 s))
abbrev answer (s : MachineState) (raw : Logical.Dig) := writeHash (beforeHash s) raw
abbrev finalState (s : MachineState) (raw : Logical.Dig) := placed (b1518 (answer s raw))
def scratchOutside (x : Word) : Prop := x.toNat < 0xdfff08 ∨ 0xdfff68 ≤ x.toNat

private theorem answerBuffer (s : MachineState) (stack : s.getReg .x2=sp) :
    (beforeHash s).getReg .x12=dst := by change s.getReg .x2+40#64=dst;rw [stack];rfl

theorem hash_frame (s : MachineState) (raw : Logical.Dig) (stack : s.getReg .x2=sp)
    (x : Word) (out:scratchOutside x) : (answer s raw).getMem x=s.getMem x := by
  have f1 (u : MachineState) (sp0 : u.getReg .x2=sp) : (b14c8 u).getMem x=u.getMem x := by
    change memEval u b14c8Sym.res.st.mem x=_
    apply memEval_eq_of_ne;intro e he
    simp only [b14c8Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval,sp0];intro h;rw [h] at out;exact absurd out (by unfold scratchOutside;decide)
  have f2 (u : MachineState) (sp0 : u.getReg .x2=sp) : (b14f8 u).getMem x=u.getMem x := by
    change memEval u b14f8Sym.res.st.mem x=_
    apply memEval_eq_of_ne;intro e he
    simp only [b14f8Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval,sp0];intro h;rw [h] at out;exact absurd out (by unfold scratchOutside;decide)
  have no:(beforeHash s).getMem x=s.getMem x:=(f2 (b14c8 (b1498 s)) stack).trans (f1 (b1498 s) stack)
  apply (writeHash_getMem_ne _ _ _ ?_ ?_ ?_ ?_).trans no
  all_goals rw [answerBuffer _ stack];rintro rfl;exact absurd out (by unfold scratchOutside;decide)

structure Fixed (s : MachineState) (tree : Nat) : Prop where
  stack : s.getReg .x2=sp
  stride : s.getReg .x16=24#64
  pool : s.getReg .x17=0x20000#64
  site : s.getReg .x18=BitVec.ofNat 64 tree
  root : s.getReg .x19=rootBuffer
  modulus : s.getReg .x6=36079#64
  factor : s.getReg .x7=22193#64

theorem merge_round (s : MachineState) (pc:s.pc=0x1498#64) (l level j tree : Nat)
    (fixed:Fixed s tree) (idx : Fin 2047) (out : Fin 2048)
    (k:s.getReg .x20=BitVec.ofNat 64 idx.val) (p:s.getReg .x30=BitVec.ofNat 64 out.val)
    (hd:s.getReg .x21=BitVec.ofNat 64 (32+256*l+4096*level+65536*j)) (left right : Logical.Dig)
    (ha:has s idx.val left) (hb:has s (idx.val+1) right) :
    SimRun keygenImage s (qQuery (Logical.mergeQuery l level j tree (Logical.project 112 left) (Logical.project 112 right))) 63
      (fun t raw z=>t=finalState s raw ∧ has t out.val raw ∧
        (∀x,scratchOutside x→(∀i:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*i.val))→
          checkOutside out.val x→t.getMem x=s.getMem x) ∧
        t.pc=(if s.getReg .x31+0xffffffffffffffff#64=0#64 then 0x1594#64 else 0x1498#64) ∧
        z=⟨63,83+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  have q:=hash_pair s pc fixed.stack idx k fixed.stride fixed.pool l level j tree left right hd fixed.site ha hb
  apply q.then_steps_var (M:=31)
  rintro t raw z ⟨rfl,atCopy,rfl⟩ _
  let u:=answer s raw
  have reg (r : Reg) : u.getReg r=(beforeHash s).getReg r:=writeHash_getReg _ _ _
  have ru:rawAt u dst raw:=raw_sha _ raw (answerBuffer _ fixed.stack)
  obtain ⟨cp,begin,ptr,words,mem⟩:=deposit u atCopy ((reg _).trans fixed.stack) ((reg _).trans fixed.root)
    out ((reg _).trans p) ((reg _).trans fixed.stride) ((reg _).trans fixed.pool) raw ru
  have r20:(b1518 u).getReg .x19=rootBuffer:=(reg .x19).trans fixed.root
  have r7:(b1518 u).getReg .x6=36079#64:=(reg .x6).trans fixed.modulus
  have r28:(b1518 u).getReg .x7=22193#64:=(reg .x7).trans fixed.factor
  obtain ⟨pr,node,other,br,_⟩:=place (b1518 u) begin out ptr r20 r7 r28 raw words
  have ctr:(b1518 u).getReg .x31=s.getReg .x31:=reg .x31
  refine ⟨31,46,_,by decide,cp.trans pr,rfl,node,?_,?_,rfl⟩
  · intro x outside dest other'
    exact (other x other').trans ((mem x dest).trans (hash_frame _ _ fixed.stack _ outside))
  · simpa only [ctr] using br

#print axioms merge_round
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open DepositBlock MergeBlock
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

/-- The caller reads all 256 original bits of the final Merkle response after
    the 112-bit projected node has been deposited in the heap. -/
theorem final_raw (s : MachineState) (raw:Logical.Dig) (tree : Nat) (fixed : Fixed s tree)
    (idx : Fin 2048) (par:s.getReg .x30=.ofNat 64 idx.val) : rawAt (finalState s raw) rootBuffer raw :=by
  let u:=answer s raw
  have reg (r : Reg) : u.getReg r=(beforeHash s).getReg r:=writeHash_getReg _ _ _
  have dstAt:(beforeHash s).getReg .x12=dst:=by change s.getReg .x2+40#64=dst;rw [fixed.stack];rfl
  have wr:=raw_sha (beforeHash s) raw dstAt
  obtain ⟨_,begin,ptr,words,_⟩:=deposit u rfl ((reg .x2).trans fixed.stack) ((reg .x19).trans fixed.root)
    idx ((reg .x30).trans par) ((reg .x16).trans fixed.stride) ((reg .x17).trans fixed.pool) raw wr
  obtain ⟨_,_,other,_⟩:=place (b1518 u) begin idx ptr ((reg .x19).trans fixed.root)
    ((reg .x6).trans fixed.modulus) ((reg .x7).trans fixed.factor) raw words
  have outside (j:Fin 4) : checkOutside idx (rootBuffer+BitVec.ofNat 64 (8*j.val)) :=by
    have ih:=j.isLt
    have large : 0x30000≤(rootBuffer+BitVec.ofNat 64 (8*j.val)).toNat:=by fin_cases j <;> decide
    have a (k:Fin 3): (arena idx+BitVec.ofNat 64 (8*k.val)).toNat<0x30000:=(span idx k).2
    have ne (k:Fin 3) : rootBuffer+BitVec.ofNat 64 (8*j.val)≠arena idx+BitVec.ofNat 64 (8*k.val) :=by
      intro eq;have v:=congrArg BitVec.toNat eq;have:=a k;omega
    exact ⟨by simpa using ne 0,ne 1,ne 2⟩
  have keep (j:Fin 4): (finalState s raw).getMem (rootBuffer+BitVec.ofNat 64 (8*j.val))=(b1518 u).getMem _:=other _ (outside j)
  exact ⟨(by simpa using (keep 0).trans words.1),(keep 1).trans words.2.1,(keep 2).trans words.2.2.1,(keep 3).trans words.2.2.2⟩

theorem return_result (s:MachineState) (raw:Logical.Dig) (pc:s.pc=0x15a0#64)
    (skip:s.getReg .x24=0xffffffffffffffff#64) (stack:s.getReg .x2=TreeReturn.stack)
    (link:s.getMem 0xdfffc8#64=0x1038#64) (saved:s.getMem 0xdffff8#64=0x100c#64)
    (value:rawAt s rootBuffer raw) : ∃ t,Steps keygenImage s 16 16 t ∧ Terminal.Returned t raw :=by
  obtain ⟨t,run,done,sp,mem⟩:=TreeReturn.finish s pc skip stack link
  exact ⟨t,run,done,sp,(mem _).trans saved,(mem _).trans value.1,(mem _).trans value.2.1,(mem _).trans value.2.2.1,(mem _).trans value.2.2.2⟩
#print axioms final_raw
#print axioms return_result
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.DepositBlock KG.MergeBlock
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def temps : List Reg := [.x5,.x8,.x9,.x10,.x11,.x12,.x20,.x21,.x30,.x31]

theorem merge_regs (s:MachineState) (raw:Logical.Dig) : RegsPreserved temps s (finalState s raw) :=by
  intro r h
  have p16e0 (u:MachineState) : (b1498 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1498Sym.res.st) (by decide +kernel) u _ r h
  have p1710 (u:MachineState) : (b14c8 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b14c8Sym.res.st) (by decide +kernel) u _ r h
  have p1740 (u:MachineState) : (b14f8 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b14f8Sym.res.st) (by decide +kernel) u _ r h
  have p1760 (u:MachineState) : (b1518 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1518Sym.res.st) (by decide +kernel) u _ r h
  have p1790 (u:MachineState) : (b1548 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1548Sym.res.st) (by decide +kernel) u _ r h
  have p17c0 (u:MachineState) : (b1578 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1578Sym.res.st) (by decide +kernel) u _ r h
  have q: (writeHash (beforeHash s) raw).getReg r=(beforeHash s).getReg r:=writeHash_getReg _ _ _
  exact (p17c0 _).trans ((p1790 _).trans ((p1760 _).trans (q.trans ((p1740 _).trans ((p1710 _).trans (p16e0 _))))))

#print axioms merge_regs
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.DepositBlock KG.MergeBlock Signer.TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000

def cursor (i j : Nat) (k : Fin 3) : Word := arena (i+j)+BitVec.ofNat 64 (8*k.val)
def region (i n : Nat) (x : Word) : Prop := ∃j,j<n ∧ ∃ k : Fin 3,x=cursor i j k
def frame (s t:MachineState) (p n:Nat) : Prop :=
  ∀ x,scratchOutside x→(∀k:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*k.val))→
    ¬region p n x→t.getMem x=s.getMem x
def input (s:MachineState) (base j n:Nat) (v:Nat→Logical.Dig) : Prop :=
  ∀k,j≤k→k<j+n→has s (2*(base+k)) (v (2*k)) ∧ has s (2*(base+k)+1) (v (2*k+1))
def output (s:MachineState) : Nat→List Logical.Dig→Prop
  | _,[]=>True
  | p,v::vs=>has s p v ∧ output s (p+1) vs

theorem next (p n:Nat) (x:Word) :
    region p (n+1) x ↔ (∃ i : Fin 3,x=cursor p 0 i) ∨ region (p+1) n x := by
  constructor
  · rintro ⟨j,hj,b,h⟩;cases j with
    | zero=>exact .inl ⟨b,h⟩
    | succ j=>exact .inr ⟨j,by omega,b,by simpa only [cursor,show p+(j+1)=p+1+j by omega] using h⟩
  · rintro (⟨b,h⟩|⟨j,hj,b,h⟩)
    · exact ⟨0,by omega,b,h⟩
    · exact ⟨j+1,by omega,b,by simpa only [cursor,show p+1+j=p+(j+1) by omega] using h⟩

private theorem numeric (i : Nat) (k:Fin 3) (sm:i<2048) :
    (arena i+BitVec.ofNat 64 (8*k.val)).toNat=0x20000+24*i+8*k.val := by
  have sk:=k.isLt
  simp only [arena,←BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem readFrame {s t:MachineState} (idx p n:Nat) (hi:idx<2048) (ho:p+n≤2048)
    (miss:idx < p ∨ p+n ≤ idx) (f:frame s t p n) (v:Logical.Dig) (old:has s idx v) : has t idx v := by
  have ext(k:Fin 3) : t.getMem (arena idx+BitVec.ofNat 64 (8*k.val))=s.getMem (arena idx+BitVec.ofNat 64 (8*k.val)):=by
    let x:=arena idx+BitVec.ofNat 64 (8*k.val)
    have low:x.toNat<0x30000:=(span ⟨idx,hi⟩ k).2
    have sc:scratchOutside x:=Or.inl (lt_trans low (by decide))
    apply f _ sc
    · intro b eq;have rb:∀a:Fin 4,0x30000≤(rootBuffer+BitVec.ofNat 64 (8*a.val)).toNat:=by decide +kernel
      change x=_ at eq;rw [eq] at low;exact (Nat.not_lt.mpr (rb b)) low
    · rintro ⟨j,hj,a,h⟩
      have vv:=congrArg BitVec.toNat h
      rw [numeric idx k hi] at vv
      simp only [cursor,numeric (p+j) a (by omega)] at vv
      have A:=k.isLt;have B:=a.isLt;omega
  have x0:t.getMem (arena idx)=s.getMem (arena idx):=by simpa using ext 0
  have x8:t.getMem (arena idx+8)=s.getMem (arena idx+8):=ext 1
  have x16:t.getMem (arena idx+16)=s.getMem (arena idx+16):=ext 2
  unfold has;rw [x0,x8,x16];exact old

theorem single {s t:MachineState} {p:Nat}
    (h:∀x,scratchOutside x→(∀k:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*k.val))→
      checkOutside p x→t.getMem x=s.getMem x) : frame s t p 1 := by
  intro x sc rb no;apply h _ sc rb
  refine ⟨fun e=>no ⟨0,by decide,0,by simpa [cursor] using e⟩,
    fun e=>no ⟨0,by decide,1,by change x=arena (p+0)+8#64;rw [Nat.add_zero];exact e⟩,
    fun e=>no ⟨0,by decide,2,by change x=arena (p+0)+16#64;rw [Nat.add_zero];exact e⟩⟩

theorem join {s u t:MachineState} {p n:Nat} (head:frame s u p 1) (rest:frame u t (p+1) n) :
    frame s t p (n+1) := by
  intro x sc rb no
  have m:=not_or.mp (fun h=>no ((next p n x).2 h))
  apply (rest x sc rb m.2).trans (head x sc rb ?_)
  rintro ⟨j,hj,k,hk⟩
  have eq:j=0:=by omega
  exact m.1 ⟨k,eq ▸ hk⟩

#print axioms readFrame
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.DepositBlock KG.MergeBlock Signer.TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def tag (l level j : Nat) : Word := .ofNat 64 (32+256*l+4096*level+65536*j)
structure Cursor (s : MachineState) (l level tree base j n : Nat) extends Fixed s tree where
  first : s.getReg .x20=.ofNat 64 (2*(base+j))
  parent : s.getReg .x30=.ofNat 64 (base+j)
  domain : s.getReg .x21=tag l level j
  delta : s.getReg .x28=65536#64
  left : s.getReg .x31=.ofNat 64 n

private theorem eqs (s:MachineState) (raw:Logical.Dig) :
   let u:=finalState s raw
   u.getReg .x20=s.getReg .x20+2#64 ∧ u.getReg .x30=s.getReg .x30+1#64 ∧
   u.getReg .x21=s.getReg .x21+s.getReg .x28 ∧ u.getReg .x31=s.getReg .x31+0xffffffffffffffff#64 ∧
   u.getReg .x28=s.getReg .x28 := by
  let a:=beforeHash s
  let b:=writeHash a raw
  have t24:b.getReg .x20=s.getReg .x20:=writeHash_getReg _ _ _
  have t31:b.getReg .x30=s.getReg .x30:=writeHash_getReg _ _ _
  have t25:b.getReg .x21=s.getReg .x21:=writeHash_getReg _ _ _
  have t29:b.getReg .x28=s.getReg .x28:=writeHash_getReg _ _ _
  have t21:b.getReg .x31=s.getReg .x31:=writeHash_getReg _ _ _
  exact ⟨congrArg (·+2#64) t24,congrArg (·+1#64) t31,congrArg₂ (·+·) t25 t29,congrArg (·+0xffffffffffffffff#64) t21,t29⟩

private theorem fixed_next (s : MachineState) (raw:Logical.Dig) (tree : Nat) (f:Fixed s tree) :
    Fixed (finalState s raw) tree := by
  let a:=beforeHash s
  let b:=writeHash a raw
  have good (r:Reg) : b.getReg r=a.getReg r:=writeHash_getReg _ _ _
  exact ⟨(good .x2).trans f.stack,(good .x16).trans f.stride,(good .x17).trans f.pool,(good .x18).trans f.site,
   (good .x19).trans f.root,(good .x6).trans f.modulus,(good .x7).trans f.factor⟩

private theorem bump (l level j : Nat) : tag l level j+65536#64=tag l level (j+1) := by
  unfold tag
  change BitVec.ofNat 64 _+BitVec.ofNat 64 65536=_
  rw [←BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64);omega

private theorem dec (n:Nat) : BitVec.ofNat 64 (n+1)+0xffffffffffffffff#64=BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem cursor_step {s:MachineState} (raw:Logical.Dig) {l level tree base j n:Nat} (c:Cursor s l level tree base j (n+1)) :
    Cursor (finalState s raw) l level tree base (j+1) n := by
  obtain ⟨f,p,d,r,i⟩:=eqs s raw
  rw [c.first] at f;rw [c.parent] at p;rw [c.domain,c.delta] at d;rw [c.left] at r
  refine ⟨fixed_next s raw tree c.toFixed,?_,?_,?_,i.trans c.delta,?_⟩
  · rw [f];change BitVec.ofNat 64 (2*(base+j))+BitVec.ofNat 64 2=_
    rw [←BitVec.ofNat_add,show 2*(base+j)+2=2*(base+(j+1)) by omega]
  · rw [p];change BitVec.ofNat 64 (base+j)+BitVec.ofNat 64 1=_
    rw [←BitVec.ofNat_add,Nat.add_assoc]
  · exact d.trans (bump l level j)
  · exact r.trans (dec n)

theorem countdown (n : Nat) (small:n<2048) :
    (BitVec.ofNat 64 (n+1)+0xffffffffffffffff#64=0#64) ↔ n=0 := by
  rw [dec]
  constructor
  · intro eq;have val:=congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at val;omega
  · rintro rfl;rfl

#print axioms cursor_step
#print axioms countdown
end ShrincsGolfCandidate.Caps2833.KG.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer Signer.TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

structure Stable (s:MachineState) : Prop where
  tree:s.getReg .x18=0#64
  stack:s.getReg .x2=sp
  root:s.getReg .x19=rootBuffer
  skip:s.getReg .x24=0xffffffffffffffff#64
  skipLink:s.getMem 0xdfffc8#64=0x1038#64
  outerLink:s.getMem 0xdffff8#64=0x100c#64

structure Constants (s:MachineState) extends Stable s where
  toFixed : Fixed s 0
  initial:s.getReg .x14=8#64
  one:s.getReg .x15=1#64
  step:s.getReg .x13=4096#64
  delta:s.getReg .x28=65536#64

structure StartRow (s:MachineState) (d:Fin 9) extends Constants s where
  pc:s.pc=0x1474#64
  depth:s.getReg .x10=.ofNat 64 (8-d.val)
  tag:s.getReg .x23=TreeHash.tag 3 (d.val+1) 0

private theorem keep (s t:MachineState) (f:Stable s) (wr:RegsPreserved [.x6,.x7,.x10,.x13,.x14,.x15,.x16,.x17,.x23,.x28] s t)
    (mem:∀x,t.getMem x=s.getMem x) : Stable t:=
  ⟨(wr .x18 (by decide)).trans f.tree,(wr .x2 (by decide)).trans f.stack,(wr .x19 (by decide)).trans f.root,
   (wr .x24 (by decide)).trans f.skip,(mem _).trans f.skipLink,(mem _).trans f.outerLink⟩

/-- The two blocks immediately after the final leaf initialize all nine mixed-top rows. -/
theorem first (s:MachineState) (pc:s.pc=0x1440#64) (f:Stable s) (level:s.getReg .x25=768#64) :
  let t:=b1470 (b1440 s)
  Steps keygenImage s 13 13 t ∧ StartRow t 0 ∧ ∀ x,t.getMem x=s.getMem x :=by
  let u:=b1440 s
  let t:=b1470 u
  have fr0:RegsPreserved [.x6,.x7,.x10,.x13,.x14,.x15,.x16,.x17,.x23,.x28] s u:=SymState.regsPreserved (by decide) s _
  have fr1:RegsPreserved [.x6,.x7,.x10,.x13,.x14,.x15,.x16,.x17,.x23,.x28] u t:=SymState.regsPreserved (by decide) u _
  have fr:RegsPreserved [.x6,.x7,.x10,.x13,.x14,.x15,.x16,.x17,.x23,.x28] s t:=fun r h=>(fr1 r h).trans (fr0 r h)
  have stable:=keep s t f fr (fun _=>rfl)
  have fixd:Fixed t 0:=⟨stable.stack,rfl,rfl,stable.tree,stable.root,rfl,rfl⟩
  refine ⟨(b1440_steps s pc (by trivial)).trans (b1470_steps u rfl (by trivial)),?_,fun _=>rfl⟩
  exact ⟨⟨stable,fixd,rfl,rfl,rfl,rfl⟩,rfl,rfl,by change s.getReg .x25+4128#64=_;rw [level];rfl⟩

private theorem bounds : ∀ d:Fin 9,
  let a:=BitVec.ofNat 64 (8-d.val)
  let b:=BitVec.ofNat 64 (2^(8-d.val))
  (wordResult .sll (1#32) (a.truncate 32)).signExtend 64=b ∧
  (b <<< 1)=.ofNat 64 (2*(2^(8-d.val))) ∧ (b <<< 32 >>> 32)=b ∧
  ((a != 8#64)=decide (d.val≠0)) :=by decide +kernel

#print axioms first
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open LeafCallBlock
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev modified : List Reg := [.x10,.x20,.x21,.x29,.x30,.x31]
private theorem liftC {s t:MachineState} (c:Constants s) (f:RegsPreserved modified s t) (mem:∀x,t.getMem x=s.getMem x) : Constants t:=by
  have stable:Stable t:=⟨(f .x18 (by decide)).trans c.tree,(f .x2 (by decide)).trans c.stack,(f .x19 (by decide)).trans c.root,
    (f .x24 (by decide)).trans c.skip,(mem _).trans c.skipLink,(mem _).trans c.outerLink⟩
  have fixed:Fixed t 0:=⟨stable.stack,(f .x16 (by decide)).trans c.toFixed.stride,(f .x17 (by decide)).trans c.toFixed.pool,stable.tree,
    stable.root,(f .x6 (by decide)).trans c.toFixed.modulus,(f .x7 (by decide)).trans c.toFixed.factor⟩
  exact ⟨stable,fixed,(f .x14 (by decide)).trans c.initial,(f .x15 (by decide)).trans c.one,
    (f .x13 (by decide)).trans c.step,(f .x28 (by decide)).trans c.delta⟩

private theorem numeric : ∀d:Fin 9,
  let a:=BitVec.ofNat 64 (8-d.val)
  let b:=BitVec.ofNat 64 (2^(8-d.val))
  (BinOp.eval (.w .sll) 1#64 a)=b ∧
  (b <<< 1)=.ofNat 64 (2*(2^(8-d.val))) ∧ (b <<< 32 >>> 32)=b ∧
  ((a != 8#64)=decide (d.val≠0)) ∧ (if d.val=0 then 62 else 2^(8-d.val))=rowWidth false 3 (d.val+1)
  :=by decide +kernel

structure Body (s:MachineState) (d:Fin 9) extends Constants s where
  pc:s.pc=0x1498#64
  depth:s.getReg .x29=.ofNat 64 (8-d.val)
  originalTag:s.getReg .x23=tag 3 (d.val+1) 0
  index:Cursor s 3 (d.val+1) 0 (2^(8-d.val)) 0 (rowWidth false 3 (d.val+1))

theorem enter (s:MachineState) (d:Fin 9) (ready:StartRow s d) :
  ∃t,Steps keygenImage s 7 7 t ∧ Body t d ∧ ∀x,t.getMem x=s.getMem x:=by
  let a:=b1474 s
  let base:=2^(8-d.val)
  have f:=numeric d
  have first:=b1474_steps s ready.pc (by trivial)
  have word:a.getReg .x30=.ofNat 64 base:=by
    change BinOp.eval (.w .sll) (s.getReg .x15) (s.getReg .x10)=_
    rw [ready.one,ready.depth];exact f.1
  have pcA:a.pc=(if d.val=0 then 0x1480#64 else 0x1488#64):=by
    change (if s.getReg .x10 != s.getReg .x14 then 0x1488#64 else 0x1480#64)=_
    rw [ready.depth,ready.initial,f.2.2.2.1];by_cases z:d.val=0 <;> simp [z]
  have fa:RegsPreserved modified s a:=SymState.regsPreserved (by decide) s _
  have mid:∃b,Steps keygenImage a 2 2 b ∧ b.pc=0x1490#64 ∧ b.getReg .x31=.ofNat 64 (if d.val=0 then 62 else base) ∧
      b.getReg .x30=a.getReg .x30 ∧ b.getReg .x29=a.getReg .x29 ∧ RegsPreserved modified a b ∧ ∀x,b.getMem x=a.getMem x:=by
    by_cases zero:d.val=0
    · refine ⟨_,b1480_steps a (by simpa only [if_pos zero] using pcA) (by trivial),rfl,?_,rfl,rfl,SymState.regsPreserved (by decide) a _,fun _=>rfl⟩
      simp only [zero,if_pos rfl];rfl
    · refine ⟨_,b1488_steps a (by simpa only [if_neg zero] using pcA) (by trivial),rfl,?_,rfl,rfl,SymState.regsPreserved (by decide) a _,fun _=>rfl⟩
      simp only [if_neg zero];change (a.getReg .x30 <<< 32 >>> 32)=_;rw [word];exact f.2.2.1
  obtain ⟨b,second,pcB,nB,parB,depthB,fb,memB⟩:=mid
  let t:=b1490 b
  have fc:RegsPreserved modified b t:=SymState.regsPreserved (by decide) b _
  have fs:RegsPreserved modified s t:=fun r h=>(fc r h).trans ((fb r h).trans (fa r h))
  have mem (x:Word):t.getMem x=s.getMem x:=memB x
  have con:=liftC ready.toConstants fs mem
  have oldTag:b.getReg .x23=tag 3 (d.val+1) 0:=(fb .x23 (by decide)).trans ((fa .x23 (by decide)).trans ready.tag)
  have par:b.getReg .x30=.ofNat 64 base:=parB.trans word
  have dep:t.getReg .x29=.ofNat 64 (8-d.val):=depthB.trans ready.depth
  rw [f.2.2.2.2] at nB
  refine ⟨t,(first.trans second).trans (b1490_steps b pcB (by trivial)),⟨con,rfl,dep,oldTag,?_⟩,mem⟩
  exact ⟨con.toFixed,by change (b.getReg .x30 <<< 1)=_;rw [par];exact f.2.1,par,oldTag,con.delta,nB⟩

#print axioms enter
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.RowGates
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 KG.DepositBlock KG.MergeBlock Signer.TreeNodes Verify.Projection OracleSpec OracleComp Signer
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev message (l tree d : Nat) (v:Nat→Logical.Dig) (j:Nat) := Logical.mergeQuery l d j tree
  (Logical.project 112 (v (2*j))) (Logical.project 112 (v (2*j+1)))

structure Done (s t:MachineState) (l tree d base j n:Nat) (xs:List Logical.Dig) (z:ExecCost) : Prop where
  pc : t.pc=0x1594#64
  cursor : Cursor t l d tree base (j+n) 0
  values : output t (base+j) xs
  length : xs.length=n
  side : frame s t (base+j) n
  regs : RegsPreserved temps s t
  bill : z=⟨63*n,(83+ORACLE_QUERY_RISCV_CYCLES)*n,n,n⟩

theorem run (s:MachineState) (l tree d base j n:Nat) (v:Nat→Logical.Dig)
    (lo:0<base) (slots:base+j+n≤1024) (width:j+n≤base)
    (pc:s.pc=if n=0 then 0x1594#64 else 0x1498#64)
    (r:Cursor s l d tree base j n) (values:input s base j n v) :
    SimRun keygenImage s (batch (fun k=>ask (message l tree d v k)) n j) (63*n) (fun t xs z=>Done s t l tree d base j n xs z) := by
  induction n generalizing s j with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([]:List Logical.Dig) (Steps.refl (image:=keygenImage) s)).conseq (by decide)
    rintro u xs z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,r,trivial,rfl,fun _ _ _ _=>rfl,RegsPreserved.refl _ _,rfl⟩
  | succ n ih=>
    let a:Fin 2047:=⟨2*(base+j),by omega⟩
    let b:Fin 2048:=⟨base+j,by omega⟩
    obtain ⟨left,right⟩:=values j (by omega) (by omega)
    have one:=merge_round s (by simpa using pc) l d j tree r.toFixed a b r.first r.parent r.domain (v (2*j)) (v (2*j+1)) left right
    let cont (x:Logical.Dig) : OracleComp HashSpec (List Logical.Dig) := do
      let xs ← batch (fun k=>ask (message l tree d v k)) n (j+1)
      pure (x::xs)
    have all:=one.bind (m₂:=63*n) (ideal₂:=cont)
      (P₂:=fun t raw _ u ys c=>∃xs,ys=raw::xs ∧ Done t u l tree d base (j+1) n xs c) (fun t raw fee pr _=>by
        obtain ⟨rfl,_,side,branch,_⟩:=pr
        have f:frame _ _ (base+j) 1:=single side
        have addr:(finalState s raw).pc=(if n=0 then 0x1594#64 else 0x1498#64):=by
          rw [branch,r.left]
          by_cases done:n=0
          · rw [if_pos ((countdown n (by omega)).2 done),if_pos done]
          · rw [if_neg (fun eq=>done ((countdown n (by omega)).1 eq)),if_neg done]
        have live:input (finalState s raw) base (j+1) n v:=by
          intro k lb ub
          obtain ⟨vl,vr⟩:=values k (by omega) (by omega)
          exact ⟨readFrame _ _ _ (by omega) (by omega) (Or.inr (by omega)) f _ vl,
                 readFrame _ _ _ (by omega) (by omega) (Or.inr (by omega)) f _ vr⟩
        have rest:=ih (finalState s raw) (j+1) (by omega) (by omega) addr (cursor_step raw r) live
        have mapped:=rest.map (fun xs:List Logical.Dig=>raw::xs)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨xs,pr,rfl⟩ _;exact ⟨xs,rfl,pr⟩)
    rw [batch]
    apply all.conseq (by omega)
    rintro t ys z ⟨u,raw,c1,c2,⟨act,node,side,_,rfl⟩,_,⟨xs,rfl,re⟩,_,rfl⟩ _
    have tail:frame u t (base+j+1) n:=by simpa only [Nat.add_assoc] using re.side
    have head:=readFrame (base+j) (base+j+1) n (by omega) (by omega) (Or.inl (by omega)) tail raw node
    refine ⟨re.pc,by simpa only [show j+1+n=j+(n+1) by omega] using re.cursor,
      ⟨head,by simpa only [Nat.add_assoc] using re.values⟩,by simp [re.length],join (single side) tail,?_,?_⟩
    · intro q nq;exact (re.regs q nq).trans ((congrArg (fun u:MachineState=>u.getReg q) act).trans (merge_regs s raw q nq))
    rw [re.bill];simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms run
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer Signer.TreeNodes Logical
set_option autoImplicit false
set_option maxHeartbeats 320000

private theorem at_index (s : MachineState) (p : Nat) (xs:List Dig) (ok:output s p xs) (i : Nat) (hi:i<xs.length) :
  has s (p+i) (xs[i]?.getD 0) :=by
  induction xs generalizing p i with
  | nil=>simp at hi
  | cons a xs ih=>
    cases i with
    | zero=>simpa using ok.1
    | succ i=>
      have h:i<xs.length:=by simpa using hi
      simpa only [List.getElem?_cons_succ,show p+(i+1)=p+1+i by omega] using ih (p+1) ok.2 i h

abbrev base (d:Fin 9) := 2^(9-(d.val+1))
def rowValues (leaves:List LeafResult) (d i:Nat) (xs:List Dig) : Dig :=
  if d=0 ∧ 62 ≤ i then ((leaves[i+62]?).getD default).raw else xs[i]?.getD 0

theorem inputs (s:MachineState) (d:Fin 9) (v:Nat→Dig) (ready:Heap.Ready s d.val v) :
    input s (base d) 0 (rowWidth false 3 (d.val+1)) v :=by
  intro i _ hi
  simpa only [base,Heap.node,Nat.zero_add] using Heap.children d ready i (by simpa only [Nat.zero_add] using hi)

theorem outputs (s t:MachineState) (d:Fin 9) (leaves:List LeafResult) (xs:List Dig)
    (done:output t (base d) xs) (len:xs.length=rowWidth false 3 (d.val+1))
    (off:frame s t (base d) (rowWidth false 3 (d.val+1))) (untouched:d.val=0→Heap.Tail s leaves) :
  Heap.Ready t (d.val+1) (fun i=>rowValues leaves d.val i xs) :=by
  intro i hi
  change has t (Heap.node (d.val+1) i) (rowValues leaves d.val i xs)
  by_cases zero:d.val=0
  · by_cases long:62 ≤ i
    · have h: i<256:=by simpa [Heap.count,zero] using hi
      rw [rowValues,if_pos ⟨zero,long⟩]
      have size: rowWidth false 3 (d.val+1)=62:=by rw [zero];rfl
      have atBase:base d=256:=by simp [base,zero]
      rw [size,atBase] at off
      have old:=untouched zero i long h
      rw [zero]
      exact readFrame (Heap.node 1 i) 256 62 (by simp [Heap.node];omega) (by decide)
        (Or.inr (by simp [Heap.node];omega)) off _ old
    · rw [rowValues,if_neg (fun h=>long h.2)]
      exact at_index t (base d) xs done i (by rw [len,zero];change i<62;omega)
  · rw [rowValues,if_neg (fun h=>zero h.1)]
    have count: Heap.count (d.val+1)=rowWidth false 3 (d.val+1):=by
      fin_cases d <;> first | exact False.elim (zero rfl) | decide
    exact at_index t (base d) xs done i (by rw [len,←count];exact hi)
#print axioms inputs
#print axioms outputs
end ShrincsGolfCandidate.Caps2833.KG.TreeHash.Row
end
