import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterCode
import ShrincsGolfCandidate.Caps2833.Verify.Chain

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.MergeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev finish (u : MachineState) := b1920 (b18f0 u)
def rawAt (s : MachineState) (a : BitVec 256) : Prop :=
  s.getMem (sp+192#64)=Projection.wordAt a 0 ∧ s.getMem (sp+184#64)=Projection.wordAt a 1 ∧
  s.getMem (sp+176#64)=Projection.wordAt a 2 ∧ s.getMem (sp+168#64)=Projection.wordAt a 3

theorem post_steps (u : MachineState) (pc : u.pc=0x18f0#64) (ss : u.getReg .x2=sp) :
    Steps verifyImage u 17 29 (finish u) := by
  have b:=b18f0_steps u pc (by simp [Result.obligs,b18f0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide)
  exact b.trans (b1920_steps _ rfl (by trivial))

theorem post_result (u : MachineState) (a : BitVec 256) (ss : u.getReg .x2=sp)
    (div:u.getReg .x26=36079#64) (fac:u.getReg .x21=22193#64) (mask:u.getReg .x20=0xffffffffffff#64)
    (w0:u.getMem dst=Projection.wordAt a 0) (w1:u.getMem (dst+8)=Projection.wordAt a 1)
    (w2:u.getMem (dst+16)=Projection.wordAt a 2) (w3:u.getMem (dst+24)=Projection.wordAt a 3) :
    rawAt (finish u) a ∧ (finish u).getReg .x10=Projection.wordAt a 0 ∧
    (finish u).getReg .x11=Projection.wordAt a 1 &&& 0xffffffffffff#64 ∧
    (finish u).getReg .x12=Projection.residue (Projection.wordAt a 2) (Projection.wordAt a 3) := by
  have r (v : MachineState):
    ((finish v).getReg .x10,(finish v).getReg .x11,(finish v).getReg .x12)=
    (v.getMem (v.getReg .x2+200#64),v.getMem (v.getReg .x2+208#64) &&& v.getReg .x20,
      rv64_remu (rv64_remu (v.getMem (v.getReg .x2+224#64)) (v.getReg .x26)*v.getReg .x21+
        rv64_remu (v.getMem (v.getReg .x2+216#64)) (v.getReg .x26)) (v.getReg .x26)):=rfl
  have rr:=r u
  rw [ss,mask,fac,div] at rr
  change _=(u.getMem dst,u.getMem (dst+8) &&& 0xffffffffffff#64,
    rv64_remu (rv64_remu (u.getMem (dst+24)) 36079#64 * 22193#64 + rv64_remu (u.getMem (dst+16)) 36079#64) 36079#64) at rr
  rw [w0,w1,w2,w3,BitVec.add_comm] at rr
  refine ⟨?_,congrArg Prod.fst rr,congrArg (fun x : Word×Word×Word=>x.2.1) rr,
    congrArg (fun x : Word×Word×Word=>x.2.2) rr⟩
  have r0:u.getMem (sp+200#64)=Projection.wordAt a 0:=w0
  have r1:u.getMem (sp+208#64)=Projection.wordAt a 1:=w1
  have r2:u.getMem (sp+216#64)=Projection.wordAt a 2:=w2
  have r3:u.getMem (sp+224#64)=Projection.wordAt a 3:=w3
  simp [rawAt,finish,b1920,b18f0,b1920Sym.res,b18f0Sym.res,Result.toState_getMem,
    Result.toState_getReg,memEval,Addr.eval,E.eval,RegFile.get,ss,sp] at r0 r1 r2 r3 ⊢
  exact ⟨r0,r1,r2,r3⟩

#print axioms post_result
end ShrincsGolfCandidate.Caps2833.Verify.MergeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerNext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev sp:Word:=MergeCall.sp
abbrev next (s:MachineState):=b1574 (b156c s)
private theorem stores (s:MachineState) (stack:s.getReg .x2=sp) (a:Word) :
  (b156c s).getMem a=(if a=sp+136#64 then s.getReg .x12 else
    if a=sp+128#64 then s.getReg .x11 else s.getMem a):=by
  simp only [b156c,Result.toState_getMem,b156cSym.res,memEval,Addr.eval,E.eval,BinOp.eval,stack]

theorem run (s:MachineState) (p:s.pc=0x156c#64) (stack:s.getReg .x2=sp) (l:Fin 4)
    (layer:s.getMem (sp+80#64)=.ofNat 64 l.val) (ans:BitVec 256) (last:MergeCall.rawAt s ans) :
    let t:=next s
    Steps verifyImage s 8 8 t ∧ t.pc=(if l.val=3 then 0x19e0#64 else 0x158c#64) ∧
    t.getReg .x30=.ofNat 64 (l.val+1) ∧ t.getReg .x31=0x12000#64 ∧
    t.getReg .x27=s.getReg .x27+0xffffffffffffffff#64 ∧ MergeCall.rawAt t ans ∧
    t.getReg .x2=sp ∧ ∀a,t.getMem a=(if a=sp+136#64 then s.getReg .x12 else
    if a=sp+128#64 then s.getReg .x11 else s.getMem a) :=by
  let u:=b156c s
  have us:u.getReg .x2=sp:=stack
  have a:=b156c_steps s p (by simp only [Result.obligs,b156cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack];decide)
  have read:u.getMem (u.getReg .x2+80#64)=.ofNat 64 l.val:=by
    rw [us,stores s stack]
    exact layer
  have b:=b1574_steps u rfl (by simp only [Result.obligs,b1574Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,us];decide)
  have ix:(next s).getReg .x30=.ofNat 64 (l.val+1):=by
    change u.getMem (u.getReg .x2+80#64)+1#64=_
    rw [read];fin_cases l <;>rfl
  have pc:(next s).pc=(if l.val=3 then 0x19e0#64 else 0x158c#64):=by
    change (if (next s).getReg .x30==4#64 then _ else _)=_
    rw [ix];fin_cases l <;>rfl
  have frame (a:Word):(next s).getMem a=(if a=sp+136#64 then s.getReg .x12 else
    if a=sp+128#64 then s.getReg .x11 else s.getMem a):=stores s stack a
  obtain ⟨x0,x1,x2,x3⟩:=last
  have raw:MergeCall.rawAt (next s) ans:=by
    unfold MergeCall.rawAt
    rw [frame,frame,frame,frame]
    exact ⟨x0,x1,x2,x3⟩
  exact ⟨a.trans b,pc,ix,rfl,rfl,raw,stack,frame⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Verify.LayerNext
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.MergeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def Projected (s : MachineState) (a : BitVec 256) : Prop :=
  rawAt s a ∧ s.getReg .x10=Projection.wordAt a 0 ∧
  s.getReg .x11=Projection.wordAt a 1 &&& 0xffffffffffff#64 ∧
  s.getReg .x12=Projection.residue (Projection.wordAt a 2) (Projection.wordAt a 3)

theorem even_run (s : MachineState) (pc:s.pc=0x18b4#64) (ss:s.getReg .x2=sp)
    (div:s.getReg .x26=36079#64) (fac:s.getReg .x21=22193#64) (mask:s.getReg .x20=0xffffffffffff#64) :
    SimRun verifyImage s (qQuery (evenQuery s)) 32
      (fun t ans c=>Projected t ans ∧ c=⟨32,173,1,1⟩) := by
  apply (even_head s pc ss).then_steps_var (M:=17)
  rintro t ans c ⟨rfl,rfl⟩ _
  let u:=writeHash (evenPre s) ans
  let v:=u
  have vs:v.getReg .x2=sp:=ss
  have vd:v.getReg .x26=36079#64:=div
  have vf:v.getReg .x21=22193#64:=fac
  have vm:v.getReg .x20=0xffffffffffff#64:=mask
  have next:=post_steps v rfl vs
  have path:=next
  obtain ⟨w0,w1,w2,w3⟩:=writeHash_getMem_words (evenPre s) ans
  have out:(evenPre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [ss];rfl
  rw [out] at w0 w1 w2 w3
  exact ⟨17,29,finish v,by decide,path,post_result v ans vs vd vf vm w0 w1 w2 w3,rfl⟩

theorem odd_run (s : MachineState) (pc:s.pc=0x19a0#64) (ss:s.getReg .x2=sp)
    (div:s.getReg .x26=36079#64) (fac:s.getReg .x21=22193#64) (mask:s.getReg .x20=0xffffffffffff#64) :
    SimRun verifyImage s (qQuery (oddQuery s)) 33
      (fun t ans c=>Projected t ans ∧ c=⟨33,174,1,1⟩) := by
  apply (odd_head s pc ss).then_steps_var (M:=18)
  rintro t ans c ⟨rfl,rfl⟩ _
  let u:=writeHash (oddPre s) ans
  let v:=b19dc u
  have vs:v.getReg .x2=sp:=ss
  have vd:v.getReg .x26=36079#64:=div
  have vf:v.getReg .x21=22193#64:=fac
  have vm:v.getReg .x20=0xffffffffffff#64:=mask
  have next:=post_steps v rfl vs
  have path:=(b19dc_steps u rfl (by trivial)).trans next
  obtain ⟨w0,w1,w2,w3⟩:=writeHash_getMem_words (oddPre s) ans
  have out:(oddPre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [ss];rfl
  rw [out] at w0 w1 w2 w3
  exact ⟨18,30,finish v,by decide,path,post_result v ans vs vd vf vm w0 w1 w2 w3,rfl⟩

#print axioms even_run
#print axioms odd_run
end ShrincsGolfCandidate.Caps2833.Verify.MergeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.MergeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev evenAfter (s : MachineState) (a : BitVec 256) := finish (writeHash (evenPre s) a)
abbrev oddAfter (s : MachineState) (a : BitVec 256) := finish (b19dc (writeHash (oddPre s) a))

theorem even_exact (s : MachineState) (pc:s.pc=0x18b4#64) (ss:s.getReg .x2=sp)
    (div:s.getReg .x26=36079#64) (fac:s.getReg .x21=22193#64) (mask:s.getReg .x20=0xffffffffffff#64) :
    SimRun verifyImage s (qQuery (evenQuery s)) 32
      (fun t ans c=>t=evenAfter s ans ∧ Projected t ans ∧ c=⟨32,173,1,1⟩) := by
  apply (even_head s pc ss).then_steps_var (M:=17)
  rintro t ans c ⟨rfl,rfl⟩ _
  let u:=writeHash (evenPre s) ans
  let v:=u
  have vs:v.getReg .x2=sp:=ss
  have vd:v.getReg .x26=36079#64:=div
  have vf:v.getReg .x21=22193#64:=fac
  have vm:v.getReg .x20=0xffffffffffff#64:=mask
  have next:=post_steps v rfl vs
  have path:=next
  obtain ⟨w0,w1,w2,w3⟩:=writeHash_getMem_words (evenPre s) ans
  have out:(evenPre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [ss];rfl
  rw [out] at w0 w1 w2 w3
  exact ⟨17,29,finish v,by decide,path,rfl,post_result v ans vs vd vf vm w0 w1 w2 w3,rfl⟩

theorem odd_exact (s : MachineState) (pc:s.pc=0x19a0#64) (ss:s.getReg .x2=sp)
    (div:s.getReg .x26=36079#64) (fac:s.getReg .x21=22193#64) (mask:s.getReg .x20=0xffffffffffff#64) :
    SimRun verifyImage s (qQuery (oddQuery s)) 33
      (fun t ans c=>t=oddAfter s ans ∧ Projected t ans ∧ c=⟨33,174,1,1⟩) := by
  apply (odd_head s pc ss).then_steps_var (M:=18)
  rintro t ans c ⟨rfl,rfl⟩ _
  let u:=writeHash (oddPre s) ans
  let v:=b19dc u
  have vs:v.getReg .x2=sp:=ss
  have vd:v.getReg .x26=36079#64:=div
  have vf:v.getReg .x21=22193#64:=fac
  have vm:v.getReg .x20=0xffffffffffff#64:=mask
  have next:=post_steps v rfl vs
  have path:=(b19dc_steps u rfl (by trivial)).trans next
  obtain ⟨w0,w1,w2,w3⟩:=writeHash_getMem_words (oddPre s) ans
  have out:(oddPre s).getReg .x12=dst:=by change s.getReg .x2+200#64=dst;rw [ss];rfl
  rw [out] at w0 w1 w2 w3
  exact ⟨18,30,finish v,by decide,path,rfl,post_result v ans vs vd vf vm w0 w1 w2 w3,rfl⟩

private theorem increment : ∀j : Fin 11,
  BinOp.eval (.w .add) (.ofNat 64 j.val) 1#64=.ofNat 64 (j.val+1) ∧
  BinOp.eval (.w .add) (.ofNat 64 j.val) 2#64=.ofNat 64 (j.val+2) := by decide +kernel

theorem iteration (u : MachineState) (j h : Fin 11) (ix:u.getReg .x13=.ofNat 64 j.val)
    (height:u.getReg .x24=.ofNat 64 h.val) :
  (finish u).getReg .x13=.ofNat 64 (j.val+1) ∧
  (finish u).pc=(if h.val<j.val+2 then 0x156c#64 else 0x1934#64) := by
  have ar:(finish u).getReg .x13=BinOp.eval (.w .add) (u.getReg .x13) 1#64:=rfl
  have pc:(finish u).pc=(if BitVec.ult (u.getReg .x24) (BinOp.eval (.w .add) (u.getReg .x13) 2#64) then 0x156c#64 else 0x1934#64):=rfl
  rw [ix,(increment j).1] at ar
  rw [ix,height,(increment j).2] at pc
  refine ⟨ar,?_⟩
  simpa only [BitVec.ult,BitVec.toNat_ofNat,decide_eq_true_eq,Nat.mod_eq_of_lt (by have :=j.isLt;omega : j.val+2<2^64), Nat.mod_eq_of_lt (by have :=h.isLt;omega : h.val<2^64)] using pc

#print axioms even_exact
#print axioms odd_exact
#print axioms iteration
end ShrincsGolfCandidate.Caps2833.Verify.MergeCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.NodePacking
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem middle (v : Nat) :
    (ChainModel.nodeOf v).2.1 ||| ((ChainModel.nodeOf v).2.2 <<< 49) = BitVec.ofNat 64 (v/2^64) := by
  let k:=v/2^113
  have shift : (BitVec.ofNat 64 k <<< 49) = (BitVec.ofNat 64 (k%2^15) <<< 49) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    omega
  unfold ChainModel.nodeOf
  rw [shift,bv_or_shift_eq_add (by omega : v/2^64%2^49<2^49) (by decide)
    (by omega : (k%2^15)*2^49<2^64)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,k];omega

theorem top (v : Nat) (hv : v<Logical.ChainSize) :
    (ChainModel.nodeOf v).2.2 >>> 15=BitVec.ofNat 64 (v/2^128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ChainModel.nodeOf,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  unfold Logical.ChainSize at hv;omega

theorem top_bit (v : Nat) (hv : v<Logical.ChainSize) : v/2^128<2 := by
  unfold Logical.ChainSize at hv;omega

theorem update (previous bit idx : Nat) (before : previous<2^idx) (single : bit<2) (small : idx<23) :
    (BitVec.ofNat 64 previous ||| (BitVec.ofNat 64 bit <<< idx)) =
      BitVec.ofNat 64 (previous+bit*2^idx) := by
  have bound : 2^idx≤2^23:=Nat.pow_le_pow_right (by decide) (by omega)
  apply bv_or_shift_eq_add before (by omega)
  have := Nat.mul_le_mul_right (2^idx) (show bit≤1 by omega)
  omega

#print axioms middle
#print axioms update
end ShrincsGolfCandidate.Caps2833.Verify.NodePacking
end
