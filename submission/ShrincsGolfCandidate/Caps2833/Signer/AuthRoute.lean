import ShrincsGolfCandidate.Caps2833.Signer.HeapLayout
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafSpills
import ShrincsGolfCandidate.Caps2833.Signer.TreeBlocksG

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base TreeNodes
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev output (k : Nat) : Word := .ofNat 64 (0x11810+24*k)

def validPair (i : Fin 2048) (k : Fin 38) : Prop :=
  (BitVec.ofNat 64 i.val ^^^ 1#64) <<< 32 >>>32 = BitVec.ofNat 64 (sibling i) ∧
  ((BitVec.ofNat 64 i.val).truncate 32 >>> 1).signExtend 64=BitVec.ofNat 64 (i.val/2) ∧
  (∀ a : Fin 3,accessValid (arena (sibling i)+BitVec.ofNat 64 (8*a.val)) 8=true) ∧
  (∀ a : Fin 3,accessValid (output k+BitVec.ofNat 64 (8*a.val)) 8=true)

theorem proofPair (i : Fin 2048) (k : Fin 38) : validPair i k := by
  have sm:=i.isLt
  have hk:=k.isLt
  have sib:sibling i<2048:=by unfold sibling;split <;> omega
  refine ⟨?_,?_,fun a=>(span (⟨sibling i,sib⟩ : Fin 2048) a).1,?_⟩
  · rw [word_flip]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide)]
    simp [BitVec.toNat_ofNat];omega
  · have i32:i.val<2^32:=by omega
    have i64:i.val<2^64:=by omega
    have s31:i.val/2<2^31:=by omega
    have s32:i.val/2<2^32:=by omega
    have s64:i.val/2<2^64:=by omega
    have q:(BitVec.ofNat 64 i.val).truncate 32 >>> 1=BitVec.ofNat 32 (i.val/2):=by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt i32,Nat.mod_eq_of_lt i64,Nat.mod_eq_of_lt s32]
    rw [q]
    apply BitVec.eq_of_toNat_eq
    have ms:(BitVec.ofNat 32 (i.val/2)).msb=false:=by
      simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt s32]
      exact decide_eq_false (Nat.not_le.mpr s31)
    simp only [BitVec.toNat_signExtend,ms,Bool.false_eq_true,if_false,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt s32,Nat.mod_eq_of_lt s64,Nat.add_zero]
  · intro a
    have ka:=a.isLt
    have val:(output k+BitVec.ofNat 64 (8*a.val)).toNat=0x11810+24*k.val+8*a.val:=by
      simp only [output,BitVec.toNat_add,BitVec.toNat_ofNat];omega
    simp [accessValid,rangeValid,val,MEMORY_BYTES];omega

theorem separate (i : Fin 2048) (k : Fin 38) (a b : Fin 3) :
    output k+BitVec.ofNat 64 (8*a.val)≠arena i+BitVec.ofNat 64 (8*b.val) := by
  intro h;have eq:=congrArg BitVec.toNat h;have i' := i.isLt;have k' := k.isLt;have a':=a.isLt;have b':=b.isLt
  have ov:(output k+BitVec.ofNat 64 (8*a.val)).toNat=0x11810+24*k.val+8*a.val:=by
    simp only [output,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have iv:(arena i+BitVec.ofNat 64 (8*b.val)).toNat=0x20000+24*i.val+8*b.val:=by
    simp only [arena,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  rw [ov,iv] at eq;omega

#check proofPair
end ShrincsGolfCandidate.Caps2833.Signer.Heap
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure CopyRegisters (s : MachineState) (i k : Nat) : Prop where
  heap : s.getReg .x12=BitVec.ofNat 64 i
  index : s.getReg .x10=BitVec.ofNat 64 k
  stride : s.getReg .x11=24#64
  dest : s.getReg .x13=0x11810#64
  src : s.getReg .x14=0x20000#64
  stop : s.getReg .x15=3#64

abbrev srcPtr (s : MachineState) := ((((s.getReg .x12 ^^^ 1#64) <<< 32) >>>32)*s.getReg .x11+s.getReg .x14)
abbrev dstPtr (s : MachineState) := (((s.getReg .x10 <<< 32) >>>32)*s.getReg .x11+s.getReg .x13)

private theorem addresses (s : MachineState) (i : Fin 2048) (k : Fin 38) (input:CopyRegisters s i k) :
    srcPtr s=arena (sibling i) ∧ dstPtr s=output k := by
  obtain ⟨eq,_,_,_⟩:=proofPair i k
  have small:=k.isLt
  have lo : ((BitVec.ofNat 64 k.val <<< 32) >>>32)=BitVec.ofNat 64 k.val := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide)]
    simp [BitVec.toNat_ofNat];omega
  simp only [srcPtr,dstPtr,input.heap,input.index,input.stride,input.src,input.dest,eq,lo]
  constructor <;> simp only [arena,output,show 24#64=BitVec.ofNat 64 24 from rfl,show 0x20000#64=BitVec.ofNat 64 0x20000 from rfl,
       show 0x11810#64=BitVec.ofNat 64 0x11810 from rfl,←BitVec.ofNat_mul,←BitVec.ofNat_add] <;> congr 1 <;> omega

theorem read (s : MachineState) (i : Fin 2048) (k : Fin 38) (pc:s.pc=0x184c#64) (input:CopyRegisters s i k) :
    Steps signImage s 12 18 (b184c s) ∧ (b184c s).pc=0x187c#64 ∧
    (b184c s).getReg .x17=arena (sibling i) ∧ (b184c s).getReg .x12=output k ∧
    (∀ a,(b184c s).getMem a=(if a=output k+16 then s.getMem (arena (sibling i)+16) else s.getMem a)) := by
  obtain ⟨ss,ds⟩:=addresses s i k input
  obtain ⟨_,_,validS,validD⟩:=proofPair i k
  have v0:accessValid (arena (sibling i)+16#64) 8=true:=validS 2
  have v1:accessValid (output k+16#64) 8=true:=validD 2
  refine ⟨b184c_steps s pc ?_,rfl,ss,ds,?_⟩
  · simp only [Result.obligs,b184cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    simp only [srcPtr,dstPtr] at ss ds
    simp [ss,ds,v0,v1]
  · intro a
    change (if a=dstPtr s+16#64 then s.getMem (srcPtr s+16#64) else s.getMem a)=_
    rw [ss,ds]
    rfl

#print axioms read
end ShrincsGolfCandidate.Caps2833.Signer.Heap
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block TreeNodes Verify.Projection
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev moved (s : MachineState) := b187c (b184c s)
def authAt (s : MachineState) (k : Nat) (raw : BitVec 256) : Prop :=
  (s.getMem (output k),s.getMem (output k+8),s.getMem (output k+16))=triple 48 raw

theorem write (s : MachineState) (i : Fin 2048) (k : Fin 38) (pc:s.pc=0x184c#64)
    (pr:CopyRegisters s i k) (raw : BitVec 256) (cell:has s (sibling i) raw) :
    Steps signImage s 19 25 (moved s) ∧ authAt (moved s) k raw ∧
    (moved s).pc=(if (3 : Nat) < i.val then 0x184c#64 else 0x1898#64) ∧ CopyRegisters (moved s) (i.val/2) (k.val+1) ∧
    (∀ x,(∀a:Fin 3,x≠output k+BitVec.ofNat 64 (8*a.val))→(moved s).getMem x=s.getMem x) := by
  obtain ⟨step,cp,src,dst,first⟩:=read s i k pc pr
  let t:=b184c s
  change ∀x,t.getMem x=(if x=output k+16 then s.getMem (arena (sibling i)+16) else s.getMem x) at first
  change t.getReg .x17=arena (sibling i) at src
  change t.getReg .x12=output k at dst
  have tt:t.getReg .x16=BitVec.ofNat 64 i.val:=pr.heap
  have iBound:=i.isLt
  have sib:sibling i<2048:=by unfold sibling;split <;> omega
  obtain ⟨_,half,safeR,safeW⟩:=proofPair i k
  have r0:accessValid (arena (sibling i)) 8=true:=by simpa using safeR 0
  have r8:accessValid (arena (sibling i)+8#64) 8=true:=safeR 1
  have w0:accessValid (output k) 8=true:=by simpa using safeW 0
  have w8:accessValid (output k+8#64) 8=true:=safeW 1
  have noAlias : arena (sibling i)≠output k+8#64 :=by simpa using (separate ⟨sibling i,sib⟩ k 1 0).symm
  have second:=b187c_steps t cp (by simp [Result.obligs,b187cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,src,dst,r0,r8,w0,w8,noAlias])
  have dis (b:Fin 3) : arena (sibling i)+BitVec.ofNat 64 (8*b.val)≠output k+16#64:=
    (separate ⟨sibling i,sib⟩ k 2 b).symm
  have same0:t.getMem (arena (sibling i))=s.getMem (arena (sibling i)):=by
    rw [first,if_neg (by simpa using dis 0)]
  have same8:t.getMem (arena (sibling i)+8#64)=s.getMem (arena (sibling i)+8#64):=by
    rw [first]
    exact if_neg (show arena (sibling i)+8#64≠output k+16 from dis 1)
  have mem (x : Word) : (b187c t).getMem x=
      if x=output k then s.getMem (arena (sibling i)) else if x=output k+8 then s.getMem (arena (sibling i)+8)
      else if x=output k+16 then s.getMem (arena (sibling i)+16) else s.getMem x := by
    simp only [b187c,Result.toState_getMem,b187cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,src,dst,same0,same8,first]
    all_goals rfl
  refine ⟨step.trans second,?_,?_,?_,?_⟩
  · have abc (x : Word) : x+8 ≠ x ∧ x+16 ≠ x ∧ x+16 ≠ x+8 := by
      constructor
      · intro eq;have q:=congrArg (·-x) eq;simp at q
      · constructor <;> intro eq <;> have q:=congrArg (·-x) eq <;> simp at q
    obtain ⟨a,b,c⟩:=abc (output k)
    change ((b187c t).getMem (output k),(b187c t).getMem (output k+8),(b187c t).getMem (output k+16))=_
    rw [mem,mem,mem]
    simp only [if_pos rfl,if_neg a,if_neg b,if_neg c,if_true]
    exact cell
  · have tst:BitVec.ult (t.getReg .x15) (t.getReg .x16)=decide ((3 : Nat) < i.val):=by
      change BitVec.ult (s.getReg .x15) (t.getReg .x16)=_;rw [pr.stop,tt]
      change decide (3<(BitVec.ofNat 64 i.val).toNat)=_;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change (if BitVec.ult (t.getReg .x15) (t.getReg .x16) then _ else _)=_
    rw [tst];simp [E.eval]
  · refine ⟨?_,?_,pr.stride,pr.dest,pr.src,pr.stop⟩
    · change ((t.getReg .x16).truncate 32 >>> 1).signExtend 64=_;rw [tt,half]
    · change s.getReg .x10+1#64=_;rw [pr.index,show 1#64=BitVec.ofNat 64 1 from rfl,←BitVec.ofNat_add]
  · intro x outside
    change (b187c t).getMem x=_
    have n0:x≠output k:=by simpa using outside 0
    rw [mem,if_neg n0,if_neg (show x≠output k+8 from outside 1),if_neg (show x≠output k+16 from outside 2)]

#print axioms write
end ShrincsGolfCandidate.Caps2833.Signer.Heap
end
