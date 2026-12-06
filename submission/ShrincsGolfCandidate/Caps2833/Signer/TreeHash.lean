import ShrincsGolfCandidate.Caps2833.Signer.TreeBlocksG
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSpills

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev sp : Word := 0xdffd90#64
abbrev src : Word := sp+56
abbrev dst : Word := sp+24

def frame (s : MachineState) := Verify.MergeCall.query (s.getMem src) (s.getMem (src+8))
  (s.getMem (src+16)) (s.getMem (src+24)) (s.getMem (src+32)) (s.getReg .x10)

theorem input (s : MachineState) (stack : s.getReg .x2=sp) : hashInput (b1740 s)=frame s := by
  apply hashInput_eq_qBlock1 _ src
  · change s.getReg .x2+56#64=src;rw [stack];rfl
  · rfl
  · decide
  · decide
  all_goals simp [b1740,Result.toState_getMem,b1740Sym.res,memEval,Addr.eval,E.eval,stack,src,sp,BinOp.eval]

theorem query (s : MachineState) (pc : s.pc=0x1740#64) (stack : s.getReg .x2=sp) (l level j tree left right : Nat)
    (header : s.getMem src=BitVec.ofNat 64 (32+256*l+4096*level+65536*j))
    (treeId : s.getMem (src+8)=BitVec.ofNat 64 tree)
    (a : s.getMem (src+16)=BitVec.ofNat 64 left)
    (b : s.getMem (src+24)=BitVec.ofNat 64 (left/2^64))
    (c : s.getMem (src+32)=BitVec.ofNat 64 right)
    (d : s.getReg .x10=BitVec.ofNat 64 (right/2^64)) :
    SimRun signImage s (qQuery (Logical.mergeQuery l level j tree left right)) 8 (fun t ans z=>
      t=writeHash (b1740 s) ans ∧ t.pc=0x1760#64 ∧ z=⟨8,7+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b1740 s
  have us:u.getReg .x10=src:=by change s.getReg .x2+56#64=src;rw [stack];rfl
  have ud:u.getReg .x12=dst:=by change s.getReg .x2+24#64=dst;rw [stack];rfl
  have valid:=hashArgumentsValid_of u src dst 1 us rfl ud (by decide) (by decide) (by decide) (by decide) (by decide)
  have inp:hashInput u=Logical.mergeQuery l level j tree left right := by
    rw [input _ stack,frame,header,treeId,a,b,c,d,Verify.MergeCall.logical]
  have front:=b1740_steps s pc (by simp [Result.obligs,b1740Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack,sp] <;> decide)
  apply (SimRun.steps_then front (SimRun.of_hash (b175c_fetch u rfl) rfl valid inp)).conseq (by decide)
  rintro t raw z ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,rfl,rfl⟩

#print axioms query
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes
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

abbrev leftAddr (s : MachineState) := ((s.getReg .x24 <<< 32) >>>32)*s.getReg .x17+s.getReg .x6
abbrev rightAddr (s : MachineState) := (((s.getReg .x24+1#64) <<< 32) >>>32)*s.getReg .x17+s.getReg .x6

private theorem addresses (s : MachineState) (idx : Fin 2047) (k : s.getReg .x24=BitVec.ofNat 64 idx.val)
    (stride : s.getReg .x17=24#64) (pool : s.getReg .x6=0x20000#64) :
    leftAddr s=arena idx.val ∧ rightAddr s=arena (idx.val+1) := by
  have sm:=idx.isLt
  have next:s.getReg .x24+1#64=BitVec.ofNat 64 (idx.val+1):=by rw [k,show 1#64=BitVec.ofNat 64 1 from rfl,←BitVec.ofNat_add]
  change _ ∧ (((s.getReg .x24+1#64) <<< 32) >>>32)*s.getReg .x17+s.getReg .x6=_
  rw [next,low32 _ (by omega),stride,pool,addr]
  unfold leftAddr
  rw [k,low32 _ (by omega),stride,pool,addr]
  trivial

structure Child (s : MachineState) (idx : Fin 2047) : Prop where
  ptr : s.getReg .x11=arena (idx.val+1)
  lo : s.getReg .x12=s.getMem (arena idx.val)
  middle : s.getReg .x5=s.getMem (arena idx.val+8)
  quotient : s.getReg .x10=s.getMem (arena idx.val+16)

theorem load (s : MachineState) (p : s.pc=0x16e0#64) (idx : Fin 2047) (k : s.getReg .x24=BitVec.ofNat 64 idx.val)
    (stride : s.getReg .x17=24#64) (pool : s.getReg .x6=0x20000#64) :
    Steps signImage s 12 18 (b16e0 s) ∧ (b16e0 s).pc=0x1710#64 ∧ Child (b16e0 s) idx ∧
    (∀x,(b16e0 s).getMem x=s.getMem x) := by
  obtain ⟨le,ri⟩:=addresses s idx k stride pool
  have hi:=idx.isLt
  have span:=TreeNodes.span (⟨idx.val,by omega⟩ : Fin 2048)
  have w0:accessValid (arena idx.val) 8=true:=by simpa using (span 0).1
  have w1:accessValid (arena idx.val+8#64) 8=true:=(span 1).1
  have w2:accessValid (arena idx.val+16#64) 8=true:=(span 2).1
  refine ⟨b16e0_steps s p ?_,rfl,⟨ri,?_,?_,?_⟩,fun _=>rfl⟩
  · simp only [Result.obligs,b16e0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change _ 
    simp [leftAddr] at le
    simp [le,w0,w1,w2]
  · change s.getMem (leftAddr s)=_;rw [le];rfl
  · change s.getMem (leftAddr s+8#64)=_;rw [le];rfl
  · change s.getMem (leftAddr s+16#64)=_;rw [le];rfl

#print axioms load
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev rootBuffer : Word := 0xdffef8#64

def rawAt (s : MachineState) (p : Word) (raw : BitVec 256) : Prop :=
  s.getMem p=ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 0 ∧ s.getMem (p+8)=ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 1 ∧ s.getMem (p+16)=ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 2 ∧
  s.getMem (p+24)=ShrincsGolfCandidate.Caps2833.Verify.Projection.wordAt raw 3

theorem raw_sha (s : MachineState) (raw : BitVec 256) (r : s.getReg .x12=dst) :
    rawAt (writeHash s raw) dst raw := by
  obtain ⟨a,b,c,d⟩:=writeHash_getMem_words s raw
  rw [r] at a b c d
  exact ⟨a,b,c,d⟩

theorem deposit (s : MachineState) (pc:s.pc=0x1760#64) (ss:s.getReg .x2=sp) (root:s.getReg .x20=rootBuffer)
    (idx : Fin 2048) (par:s.getReg .x31=BitVec.ofNat 64 idx.val)
    (stride:s.getReg .x17=24#64) (base:s.getReg .x6=0x20000#64)
    (raw : BitVec 256) (words:rawAt s dst raw) :
    Steps signImage s 12 15 (b1760 s) ∧ (b1760 s).pc=0x1790#64 ∧ (b1760 s).getReg .x10=arena idx.val ∧
    rawAt (b1760 s) rootBuffer raw ∧ (∀x, (∀i:Fin 4,x≠rootBuffer+BitVec.ofNat 64 (8*i.val)) →
       (b1760 s).getMem x=s.getMem x) := by
  have small:=idx.isLt
  have lo : ((BitVec.ofNat 64 idx.val <<< 32) >>>32)=BitVec.ofNat 64 idx.val := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide)]
    simp only [BitVec.toNat_ofNat];omega
  have a : BitVec.ofNat 64 idx.val*24#64+0x20000#64=arena idx.val:=by
    rw [show 24#64=BitVec.ofNat 64 24 from rfl,show 0x20000#64=BitVec.ofNat 64 0x20000 from rfl,
      ←BitVec.ofNat_mul,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
  obtain ⟨v0,v1,v2,v3⟩:=words
  refine ⟨b1760_steps s pc ?_,rfl,?_,?_,?_⟩
  · simp [Result.obligs,b1760Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp,root,rootBuffer] <;> decide
  · change (((s.getReg .x31 <<< 32) >>>32)*s.getReg .x17+s.getReg .x6)=_
    rw [par,lo,stride,base,a]
  · exact ⟨by simpa [b1760,b1760Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v0,
      by simpa [b1760,b1760Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v1,
      by simpa [b1760,b1760Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v2,
      by simpa [b1760,b1760Sym.res,Result.toState_getMem,memEval,Addr.eval,E.eval,BinOp.eval,root,ss,sp,dst,rootBuffer] using v3⟩
  · intro x outside
    change memEval s b1760Sym.res.st.mem x=_
    apply memEval_eq_of_ne
    intro e he
    simp only [b1760Sym.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals simp only [Addr.eval,E.eval,root]
    all_goals first | exact outside 0 | exact outside 1 | exact outside 2 | exact outside 3

#print axioms deposit
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Request (s : MachineState) (w site left right : Nat) : Prop where
  tag : s.getMem src=BitVec.ofNat 64 w
  tree : s.getMem (src+8)=BitVec.ofNat 64 site
  leftLo : s.getMem (src+16)=BitVec.ofNat 64 left
  leftHi : s.getMem (src+24)=BitVec.ofNat 64 (left/2^64)
  rightLo : s.getMem (src+32)=BitVec.ofNat 64 right
  rightHi : s.getReg .x10=BitVec.ofNat 64 (right/2^64)

private theorem write0 (s : MachineState) (stack:s.getReg .x2=sp) :
    (b1710 s).getMem src=s.getReg .x25 := by
  simp [b1710,Result.toState_getMem,b1710Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,stack] <;> rfl

private theorem write1 (s : MachineState) (stack:s.getReg .x2=sp) :
    (b1710 s).getMem (src+8)=s.getReg .x19 := by
  simp [b1710,Result.toState_getMem,b1710Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,stack] <;> rfl

private theorem write2 (s : MachineState) (stack:s.getReg .x2=sp) :
    (b1710 s).getMem (src+16)=s.getReg .x12 := by
  simp [b1710,Result.toState_getMem,b1710Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,stack] <;> rfl

private theorem write3 (s : MachineState) (stack:s.getReg .x2=sp) :
    (b1710 s).getMem (src+24)=s.getReg .x10 <<< 48 ||| s.getReg .x5 := by
  simp [b1710,Result.toState_getMem,b1710Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,stack] <;> rfl

private theorem write4 (s : MachineState) (stack:s.getReg .x2=sp) :
    (b1710 s).getMem (src+32)=s.getMem (s.getReg .x11) := by
  simp [b1710,Result.toState_getMem,b1710Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,RegFile.get,src,sp,stack] <;> rfl

private theorem rhsHi (s : MachineState) :
    (b1710 s).getReg .x10=s.getMem (s.getReg .x11+16) <<< 48 ||| s.getMem (s.getReg .x11+8) := by
  simp [b1710,Result.toState_getReg,b1710Sym.res,RegFile.get,Addr.eval,E.eval,BinOp.eval] <;> rfl

theorem prepare (s : MachineState) (pc : s.pc=0x1710#64) (stack : s.getReg .x2=sp) (idx : Fin 2047)
    (hd tr : Nat) (left right : Logical.Dig) (ch : Child s idx)
    (tw : s.getReg .x25=BitVec.ofNat 64 hd) (ts : s.getReg .x19=BitVec.ofNat 64 tr)
    (a : has s idx.val left) (b : has s (idx.val+1) right) :
    Steps signImage s 12 12 (b1710 s) ∧ (b1710 s).pc=0x1740#64 ∧
    Request (b1710 s) hd tr (Logical.project 112 left) (Logical.project 112 right) := by
  obtain ⟨le,lh⟩:=nodeWords s idx.val left a
  obtain ⟨re,rh⟩:=nodeWords s (idx.val+1) right b
  have sm:=idx.isLt
  have span:=TreeNodes.span (⟨idx.val+1,by omega⟩ : Fin 2048)
  have w0:accessValid (arena (idx.val+1)) 8=true:=by simpa using (span 0).1
  have w1:accessValid (arena (idx.val+1)+8#64) 8=true:=(span 1).1
  have w2:accessValid (arena (idx.val+1)+16#64) 8=true:=(span 2).1
  have ex:=b1710_steps s pc (by simp [Result.obligs,b1710Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ch.ptr,stack,sp,w0,w1,w2] <;> decide)
  refine ⟨ex,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact (write0 s stack).trans tw
  · exact (write1 s stack).trans ts
  · exact (write2 s stack).trans (ch.lo.trans le)
  · rw [write3 s stack,ch.quotient,ch.middle];exact lh
  · rw [write4 s stack,ch.ptr];exact re
  · rw [rhsHi,ch.ptr];exact rh

theorem hash_pair (s : MachineState) (pc : s.pc=0x16e0#64) (stack : s.getReg .x2=sp)
    (idx : Fin 2047) (k : s.getReg .x24=BitVec.ofNat 64 idx.val)
    (stride : s.getReg .x17=24#64) (pool : s.getReg .x6=0x20000#64)
    (l level j tree : Nat) (left right : Logical.Dig)
    (hd : s.getReg .x25=BitVec.ofNat 64 (32+256*l+4096*level+65536*j)) (site : s.getReg .x19=BitVec.ofNat 64 tree)
    (a : has s idx.val left) (b : has s (idx.val+1) right) :
    SimRun signImage s (qQuery (Logical.mergeQuery l level j tree (Logical.project 112 left) (Logical.project 112 right))) 32
      (fun t ans z=>t=writeHash (b1740 (b1710 (b16e0 s))) ans ∧ t.pc=0x1760#64 ∧
      z=⟨32,37+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  obtain ⟨front,enter,child,mem⟩:=load s pc idx k stride pool
  have al : has (b16e0 s) idx.val left:=by simpa only [has,mem] using a
  have ar : has (b16e0 s) (idx.val+1) right:=by simpa only [has,mem] using b
  obtain ⟨frame,reach,r⟩:=prepare (b16e0 s) enter stack idx _ _ left right child hd site al ar
  have sha:=query (b1710 (b16e0 s)) reach stack l level j tree _ _ r.tag r.tree r.leftLo r.leftHi r.rightLo r.rightHi
  apply (SimRun.steps_then (front.trans frame) sha).conseq (by decide)
  rintro t ans z ⟨ca,⟨rfl,pos,rfl⟩,_,rfl⟩ _
  exact ⟨rfl,pos,rfl⟩

#check hash_pair
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.TreeHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev placed (s : MachineState) := b17c0 (b1790 s)

def checkOutside (i : Nat) (x : Word) : Prop := x≠arena i ∧ x≠arena i+8 ∧ x≠arena i+16

private theorem stages (s : MachineState) (x : Word) : (placed s).getMem x=
    (if x=s.getReg .x10+8 then (b1790 s).getReg .x11
     else if x=s.getReg .x10+16 then (b1790 s).getReg .x5
     else if x=s.getReg .x10 then (b1790 s).getReg .x12 else s.getMem x) := by
  have front:(b1790 s).getMem x=(if x=s.getReg .x10 then (b1790 s).getReg .x12 else s.getMem x):=by
    simp only [b1790,Result.toState_getReg,Result.toState_getMem,b1790Sym.res,RegFile.get,memEval,Addr.eval,E.eval,BitVec.add_zero]
  change (b17c0 (b1790 s)).getMem x=_
  simp only [b17c0,Result.toState_getMem,b17c0Sym.res,memEval,Addr.eval,E.eval,front]
  have keep:(b1790 s).getReg .x10=s.getReg .x10:=rfl
  rw [keep]
  by_cases a:x=s.getReg .x10+16 <;> by_cases b:x=s.getReg .x10+8 <;> simp_all

private theorem mask_order (x y : Word) : rv64_remu (rv64_remu y 36079#64 * 22193#64 + rv64_remu x 36079#64) 36079#64=residue x y := by
  unfold residue;rw [BitVec.add_comm]

private theorem projected (s : MachineState) (raw : BitVec 256) (root:s.getReg .x20=rootBuffer)
    (hi:s.getReg .x7=36079#64) (mul:s.getReg .x28=22193#64) (words:rawAt s rootBuffer raw) :
    ((b1790 s).getReg .x12,(b1790 s).getReg .x11,(b1790 s).getReg .x5)=triple 48 raw := by
  obtain ⟨v0,v1,v2,v3⟩:=words
  change s.getMem (rootBuffer+8#64)=_ at v1
  change s.getMem (rootBuffer+16#64)=_ at v2
  change s.getMem (rootBuffer+24#64)=_ at v3
  simp only [b1790,Result.toState_getReg,b1790Sym.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,
     root,hi,mul,v0,v1,v2,v3,mask_order,triple]
  rfl

theorem place (s : MachineState) (pc:s.pc=0x1790#64) (idx : Fin 2048) (par:s.getReg .x10=arena idx.val)
    (root:s.getReg .x20=rootBuffer) (hi:s.getReg .x7=36079#64) (mul:s.getReg .x28=22193#64)
    (raw : BitVec 256) (words:rawAt s rootBuffer raw) :
    Steps signImage s 19 31 (placed s) ∧ has (placed s) idx.val raw ∧
    (∀x,checkOutside idx.val x→ (placed s).getMem x=s.getMem x) ∧
    (placed s).pc=(if s.getReg .x21+0xffffffffffffffff#64=0#64 then 0x17dc#64 else 0x16e0#64) ∧
    (placed s).getReg .x31=s.getReg .x31+1 ∧ (placed s).getReg .x24=s.getReg .x24+2 ∧
    (placed s).getReg .x25=s.getReg .x25+s.getReg .x29 := by
  have valid:∀k:Fin 3,accessValid (arena idx+BitVec.ofNat 64 (8*k.val)) 8=true:=fun k=>(span idx k).1
  have v0:accessValid (arena idx.val) 8=true:=by simpa using valid 0
  have v8:accessValid (arena idx.val+8#64) 8=true:=valid 1
  have v16:accessValid (arena idx.val+16#64) 8=true:=valid 2
  have p':(b1790 s).getReg .x10=arena idx:=par
  have first:=b1790_steps s pc (by simp [Result.obligs,b1790Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,root,rootBuffer,par,v0] <;> decide)
  have last:=b17c0_steps (b1790 s) rfl (by simp [Result.obligs,b17c0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p',v8,v16])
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
  · have q:(b1790 s).getReg .x21=s.getReg .x21:=rfl
    simp only [placed,b17c0,Result.toState_pc,b17c0Sym.res,E.eval,CmpOp.eval,BinOp.eval,q,beq_iff_eq]
    all_goals split <;> simp_all

#print axioms place
end ShrincsGolfCandidate.Caps2833.Signer.TreeHash
end
