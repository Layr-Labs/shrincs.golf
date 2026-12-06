import ShrincsGolfCandidate.Caps2833.WirePackPushEdges2
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00
import ShrincsGolfCandidate.Caps2833.WirePackProof.Body14
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes
import ShrincsGolfCandidate.Caps2833.WireRouteRow10
import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def Invocation (id : Fin 9) (b top r d : Nat) (s : MachineState) : Prop :=
  if top=0 then s.pc=emptyPC id ∧ s.getReg (emptySource id)=W d ∧ (setsZero id=false → sizeValue id s=0)
  else s.pc=(signature id).pc ∧ s.getReg (signature id).pointer=cell b 0 ∧ s.getReg (signature id).counter=0#64 ∧
    s.getReg (signature id).radixReg=W r ∧ s.getReg (signature id).carryReg=W d

theorem invoke (id : Fin 9) (b top n r d : Nat) (s : MachineState) (lo : 32≤b) (room : b<0xf00000)
    (al : b%8=0) (bank : Bank b top n s) (rad : r≤B) (small : d<r) (overall : n*r+d<2^587)
    (pr : Invocation id b top r d s) (stk : s.getReg .x2=W (b-32)) (base : s.getReg .x28=cell b 0) :
    ∃ t k c,Steps signImage s k c t ∧ c≤230 ∧ t.pc=finishPC id ∧ Bank b (nextTop n r d top) (n*r+d) t ∧
      Return id (nextTop n r d top) s t ∧ RegsPreserved (appendChanges id) s t ∧ MemEqOutside (stackFrame b) s t := by
  by_cases z : top=0
  · subst top;have zn:n=0:=by have :=bank.fits;simp at this;omega
    subst n
    unfold Invocation at pr;rw [if_pos rfl] at pr
    obtain ⟨pc,input,size⟩:=pr
    simpa only [Nat.zero_mul,Nat.zero_add] using push_empty id b r d s lo room al rad small pc stk base bank.length input size
  · unfold Invocation at pr;rw [if_neg z] at pr
    obtain ⟨pc,ptr,index,rv,cv⟩:=pr
    have cur : Cursor (signature id) b top n r d 0 s := by
      refine ⟨?_,stk,ptr,index,rv,?_,bank.length,?_⟩
      · change s.pc=(if 0<top then _ else _);rw [if_pos (by omega)];exact pc
      · rw [show carry n r d 0=d by simp [carry,Nat.mod_one]];exact cv
      · intro j hj;simpa only [Nat.not_lt_zero,if_false] using bank.cells j hj
    exact push_pos id b top n r d s lo room al bank (by omega) rad small overall cur base

theorem length_sext : ∀j : Fin 20,
    BinOp.eval (.w .add) (W j.val) (0#64)=W j.val ∧ (W j.val==0#64)=decide (j.val=0) := by decide +kernel

theorem pointer_eq (b : Nat) (lo : 32≤b) : W (b-32)+36#64=cell b 0 := by
  change W (b-32)+W 36=W (b+4*(0+1));rw [←BitVec.ofNat_add];congr 1;omega
#print axioms invoke
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false

def nextId (i : Fin 7) : Fin 9 := ⟨i.val+1,by omega⟩
def prevId (i : Fin 7) : Fin 9 := ⟨i.val,by omega⟩
def quotientAddr (s : MachineState) (i : Fin 7) := s.getReg .x13+W (12+16*(i.val-3))
def radixAddr (s : MachineState) (i : Fin 7) :=
  if i.val<3 then s.getReg .x11+W (4*(2-i.val)) else s.getReg .x5+W (4*(6-i.val))
def supplied (s : MachineState) (i : Fin 7) := match i.val with
  | 0 => s.getReg .x15 | 1 => s.getReg .x16 | 2 => s.getReg .x17
  | _ => (s.getWord32 (quotientAddr s i)).zeroExtend 64
def setupRegs : List Reg := [.x21,.x22,.x23,.x24,.x25]

def CallSetup (i : Fin 7) : Prop := ∀(b top r d : Nat) (s : MachineState),32≤b → top≤19 →
  s.pc=finishPC (prevId i) → s.getReg .x2=W (b-32) → sizeValue (prevId i) s=W top →
  supplied s i=W d → accessValid (quotientAddr s i) 4=true →
  accessValid (radixAddr s i) 4=true → (s.getWord32 (radixAddr s i)).zeroExtend 64=W r →
  ∃ t k,Steps signImage s k k t ∧ k≤6 ∧ Invocation (nextId i) b top r d t ∧
    RegsPreserved setupRegs s t ∧ ∀q,t.getMem q=s.getMem q
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem call1 : CallSetup 0 := by
  intro b top r d s lo cap pc stk preSize source safeQ safeR rv
  change s.getReg .x22=W top at preSize
  let a:=s
  let u:=b2bdc a
  have U:=b2bdc_steps a pc (by trivial)
  have e : u.getReg .x22=W top := by
    change BinOp.eval (.w .add) (s.getReg .x22) 0#64=_
    rw [preSize];exact (length_sext ⟨top,by omega⟩).1
  have branch : u.pc=(if top=0 then 0x2f84#64 else 0x2be4#64) := by
    change (if (u.getReg .x22==0#64) then 0x2f84#64 else 0x2be4#64)=_
    rw [e,show (W top==0#64)=decide (top=0) from (length_sext ⟨top,by omega⟩).2];simp
  by_cases z : top=0
  · rw [if_pos z] at branch
    refine ⟨u,2,U,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_pos z]
      refine ⟨branch,source,?_⟩
      intro _;change u.getReg .x22=0;simpa [z] using e
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg z] at branch
    let v:=b2be4 u
    let t:=b2be8 v
    have V:=b2be4_steps u branch safeR
    have vp : v.pc=0x2be8#64 := by change u.pc+4=_;rw [branch];rfl
    have T:=b2be8_steps v vp (by trivial)
    have ptr : s.getReg .x2+36#64=cell b 0:=stk ▸ pointer_eq b lo
    refine ⟨t,6,(U.trans V).trans T,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_neg z]
      exact ⟨rfl,ptr,rfl,rv,source⟩
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms call1
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem call2 : CallSetup 1 := by
  intro b top r d s lo cap pc stk preSize source safeQ safeR rv
  change s.getReg .x22=W top at preSize
  let a:=s
  let u:=b2c34 a
  have U:=b2c34_steps a pc (by trivial)
  have e : u.getReg .x22=W top := by
    change BinOp.eval (.w .add) (s.getReg .x22) 0#64=_
    rw [preSize];exact (length_sext ⟨top,by omega⟩).1
  have branch : u.pc=(if top=0 then 0x2f90#64 else 0x2c3c#64) := by
    change (if (u.getReg .x22==0#64) then 0x2f90#64 else 0x2c3c#64)=_
    rw [e,show (W top==0#64)=decide (top=0) from (length_sext ⟨top,by omega⟩).2];simp
  by_cases z : top=0
  · rw [if_pos z] at branch
    refine ⟨u,2,U,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_pos z]
      refine ⟨branch,source,?_⟩
      intro _;change u.getReg .x22=0;simpa [z] using e
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg z] at branch
    let v:=b2c3c u
    let t:=b2c40 v
    have V:=b2c3c_steps u branch safeR
    have vp : v.pc=0x2c40#64 := by change u.pc+4=_;rw [branch];rfl
    have T:=b2c40_steps v vp (by trivial)
    have ptr : s.getReg .x2+36#64=cell b 0:=stk ▸ pointer_eq b lo
    refine ⟨t,6,(U.trans V).trans T,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_neg z]
      exact ⟨rfl,ptr,rfl,rv,source⟩
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms call2
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem call3 : CallSetup 2 := by
  intro b top r d s lo cap pc stk preSize source safeQ safeR rv
  change s.getReg .x22=W top at preSize
  let a:=s
  let u:=b2c8c a
  have U:=b2c8c_steps a pc (by trivial)
  have e : u.getReg .x22=W top := by
    change BinOp.eval (.w .add) (s.getReg .x22) 0#64=_
    rw [preSize];exact (length_sext ⟨top,by omega⟩).1
  have branch : u.pc=(if top=0 then 0x2f9c#64 else 0x2c94#64) := by
    change (if (u.getReg .x22==0#64) then 0x2f9c#64 else 0x2c94#64)=_
    rw [e,show (W top==0#64)=decide (top=0) from (length_sext ⟨top,by omega⟩).2];simp
  by_cases z : top=0
  · rw [if_pos z] at branch
    refine ⟨u,2,U,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_pos z]
      refine ⟨branch,source,?_⟩
      intro _;change u.getReg .x22=0;simpa [z] using e
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg z] at branch
    let v:=b2c94 u
    let t:=b2c98 v
    have V:=b2c94_steps u branch safeR
    have vp : v.pc=0x2c98#64 := by change u.pc+4=_;rw [branch];rfl
    have T:=b2c98_steps v vp (by trivial)
    have ptr : s.getReg .x2+36#64=cell b 0:=stk ▸ pointer_eq b lo
    refine ⟨t,6,(U.trans V).trans T,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_neg z]
      exact ⟨rfl,ptr,rfl,rv,source⟩
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms call3
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem call4 : CallSetup 3 := by
  intro b top r d s lo cap pc stk preSize source safeQ safeR rv
  change s.getReg .x22=W top at preSize
  let a:=b2ce4 s
  have P:=b2ce4_steps s pc safeQ
  have pa : a.pc=0x2ce8#64 := by change s.pc+4=_;rw [pc];rfl
  have src : a.getReg .x21=W d := source
  let u:=b2ce8 a
  have U:=b2ce8_steps a pa (by trivial)
  have e : u.getReg .x22=W top := by
    change BinOp.eval (.w .add) (s.getReg .x22) 0#64=_
    rw [preSize];exact (length_sext ⟨top,by omega⟩).1
  have branch : u.pc=(if top=0 then 0x2fa8#64 else 0x2cf0#64) := by
    change (if (u.getReg .x22==0#64) then 0x2fa8#64 else 0x2cf0#64)=_
    rw [e,show (W top==0#64)=decide (top=0) from (length_sext ⟨top,by omega⟩).2];simp
  by_cases z : top=0
  · rw [if_pos z] at branch
    refine ⟨u,3,P.trans U,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_pos z]
      refine ⟨branch,src,?_⟩
      intro h;contradiction
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg z] at branch
    let v:=b2cf0 u
    let t:=b2cf4 v
    have V:=b2cf0_steps u branch safeR
    have vp : v.pc=0x2cf4#64 := by change u.pc+4=_;rw [branch];rfl
    have T:=b2cf4_steps v vp (by trivial)
    have ptr : s.getReg .x2+36#64=cell b 0:=stk ▸ pointer_eq b lo
    refine ⟨t,6,((P.trans U).trans V).trans T,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_neg z]
      exact ⟨rfl,ptr,rfl,rv,src⟩
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms call4
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem call5 : CallSetup 4 := by
  intro b top r d s lo cap pc stk preSize source safeQ safeR rv
  change s.getReg .x23=W top at preSize
  let a:=b2d3c s
  have P:=b2d3c_steps s pc safeQ
  have pa : a.pc=0x2d40#64 := by change s.pc+4=_;rw [pc];rfl
  have src : a.getReg .x21=W d := source
  let u:=b2d40 a
  have U:=b2d40_steps a pa (by trivial)
  have e : u.getReg .x23=W top := by
    change BinOp.eval (.w .add) (s.getReg .x23) 0#64=_
    rw [preSize];exact (length_sext ⟨top,by omega⟩).1
  have branch : u.pc=(if top=0 then 0x2d78#64 else 0x2d48#64) := by
    change (if (u.getReg .x23==0#64) then 0x2d78#64 else 0x2d48#64)=_
    rw [e,show (W top==0#64)=decide (top=0) from (length_sext ⟨top,by omega⟩).2];simp
  by_cases z : top=0
  · rw [if_pos z] at branch
    refine ⟨u,3,P.trans U,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_pos z]
      refine ⟨branch,src,?_⟩
      intro _;change u.getReg .x23=0;simpa [z] using e
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg z] at branch
    let v:=b2d48 u
    let t:=b2d4c v
    have V:=b2d48_steps u branch safeR
    have vp : v.pc=0x2d4c#64 := by change u.pc+4=_;rw [branch];rfl
    have T:=b2d4c_steps v vp (by trivial)
    have ptr : s.getReg .x2+36#64=cell b 0:=stk ▸ pointer_eq b lo
    refine ⟨t,6,((P.trans U).trans V).trans T,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_neg z]
      exact ⟨rfl,ptr,rfl,rv,src⟩
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms call5
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem call6 : CallSetup 5 := by
  intro b top r d s lo cap pc stk preSize source safeQ safeR rv
  change s.getReg .x23=W top at preSize
  let a:=b2d94 s
  have P:=b2d94_steps s pc safeQ
  have pa : a.pc=0x2d98#64 := by change s.pc+4=_;rw [pc];rfl
  have src : a.getReg .x21=W d := source
  let u:=b2d98 a
  have U:=b2d98_steps a pa (by trivial)
  have e : u.getReg .x23=W top := by
    change BinOp.eval (.w .add) (s.getReg .x23) 0#64=_
    rw [preSize];exact (length_sext ⟨top,by omega⟩).1
  have branch : u.pc=(if top=0 then 0x2dd0#64 else 0x2da0#64) := by
    change (if (u.getReg .x23==0#64) then 0x2dd0#64 else 0x2da0#64)=_
    rw [e,show (W top==0#64)=decide (top=0) from (length_sext ⟨top,by omega⟩).2];simp
  by_cases z : top=0
  · rw [if_pos z] at branch
    refine ⟨u,3,P.trans U,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_pos z]
      refine ⟨branch,src,?_⟩
      intro _;change u.getReg .x23=0;simpa [z] using e
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg z] at branch
    let v:=b2da0 u
    let t:=b2da4 v
    have V:=b2da0_steps u branch safeR
    have vp : v.pc=0x2da4#64 := by change u.pc+4=_;rw [branch];rfl
    have T:=b2da4_steps v vp (by trivial)
    have ptr : s.getReg .x2+36#64=cell b 0:=stk ▸ pointer_eq b lo
    refine ⟨t,6,((P.trans U).trans V).trans T,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_neg z]
      exact ⟨rfl,ptr,rfl,rv,src⟩
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms call6
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section

namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem call7 : CallSetup 6 := by
  intro b top r d s lo cap pc stk preSize source safeQ safeR rv
  change s.getReg .x23=W top at preSize
  let a:=b2dec s
  have P:=b2dec_steps s pc safeQ
  have pa : a.pc=0x2df0#64 := by change s.pc+4=_;rw [pc];rfl
  have src : a.getReg .x22=W d := source
  let u:=b2df0 a
  have U:=b2df0_steps a pa (by trivial)
  have e : u.getReg .x23=W top := by
    change BinOp.eval (.w .add) (s.getReg .x23) 0#64=_
    rw [preSize];exact (length_sext ⟨top,by omega⟩).1
  have branch : u.pc=(if top=0 then 0x2fb4#64 else 0x2df8#64) := by
    change (if (u.getReg .x23==0#64) then 0x2fb4#64 else 0x2df8#64)=_
    rw [e,show (W top==0#64)=decide (top=0) from (length_sext ⟨top,by omega⟩).2];simp
  by_cases z : top=0
  · rw [if_pos z] at branch
    refine ⟨u,3,P.trans U,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_pos z]
      refine ⟨branch,src,?_⟩
      intro h;contradiction
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
  · rw [if_neg z] at branch
    let v:=b2df8 u
    let t:=b2dfc v
    have V:=b2df8_steps u branch safeR
    have vp : v.pc=0x2dfc#64 := by change u.pc+4=_;rw [branch];rfl
    have T:=b2dfc_steps v vp (by trivial)
    have ptr : s.getReg .x2+36#64=cell b 0:=stk ▸ pointer_eq b lo
    refine ⟨t,6,((P.trans U).trans V).trans T,by decide,?_,?_,fun _=>rfl⟩
    · unfold Invocation;rw [if_neg z]
      exact ⟨rfl,ptr,rfl,rv,src⟩
    · intro k h;cases k <;> first | exact False.elim (h (by decide)) | rfl
#print axioms call7
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def initChanges : List Reg := [.x21,.x23,.x24,.x25,.x29]
theorem first_branch (s : MachineState) (p : s.pc=0x2b7c#64) (n : Nat) (hn:n<B) (input:s.getReg .x6=W n) :
    ∃t,Steps signImage s 1 1 t ∧ t.pc=(if n=0 then emptyPC 0 else 0x2b80#64) ∧ RegsPreserved [] s t ∧
       ∀ q,t.getMem q=s.getMem q := by
  refine ⟨_,b2b7c_steps s p (by trivial),?_,(by intro j _;cases j <;>rfl),fun _=>rfl⟩
  change (if (s.getReg .x6==0#64) then 0x2f74#64 else 0x2b80#64)=_
  rw [input];by_cases z:n=0
  · subst n;rfl
  · have ne : W n≠0#64 := by intro e;have v:=congrArg BitVec.toNat e;change n%2^64=0 at v;change n<2^32 at hn;omega
    simp [ne,z]

theorem first_positive (b n r d : Nat) (s : MachineState) (p : s.pc=0x2b80#64)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (hn : n<B) (nz : 0<n)
    (stk : s.getReg .x2=W (b-32)) (v : s.getReg .x6=W n) (digit : s.getReg .x14=W d)
    (safe : accessValid (s.getReg .x11+12#64) 4=true) (rad : (s.getWord32 (s.getReg .x11+12#64)).zeroExtend 64=W r) :
    ∃t,Steps signImage s 7 7 t ∧ Bank b 1 n t ∧ Invocation 0 b 1 r d t ∧
       RegsPreserved initChanges s t ∧ MemEqOutside (stackFrame b) s t := by
  let a:=b2b80 s
  let u:=b2b84 a
  let v1:=b2b88 u
  let v2:=b2b8c v1
  let v3:=b2b90 v2
  let t:=b2b94 v3
  have ea : s.getReg .x2+112#64=topCell b := by rw [stk];exact header_at b lo
  have eb : s.getReg .x2+36#64=cell b 0 := by rw [stk];exact pointer_eq b lo
  have U:=b2b84_steps a (by rfl) safe
  have V1:=b2b88_steps u (by change a.pc+4=_;rfl) (by trivial)
  have V2:=b2b8c_steps v1 (by rfl) (by change accessValid (s.getReg .x2+112#64) 4=true;rw [ea];exact top_valid b al room)
  have V3:=b2b90_steps v2 (by change v1.pc+4=_;rfl) (by change accessValid (s.getReg .x2+36#64) 4=true;rw [eb];exact cell_valid b 0 al room (by decide))
  have T:=b2b94_steps v3 (by change v1.pc+4+4=_;rfl) (by trivial)
  let c:=s.setWord32 (topCell b) 1
  let e:=c.setWord32 (cell b 0) (.ofNat 32 n)
  have mem : ∀q,t.getMem q=e.getMem q := by
    intro q;change ((s.setWord32 (s.getReg .x2+112#64) 1).setWord32 (s.getReg .x2+36#64) ((s.getReg .x6).truncate 32)).getMem q=_
    rw [ea,eb,v,truncated]
  have frame := (store_length_frame b room al s 1).trans (bank_frame b c e (scratch_store b 1 al room (by decide) c _))
  have run:=(((((b2b80_steps s p (by trivial)).trans U).trans V1).trans V2).trans V3).trans T
  refine ⟨t,run,?_,?_,?_,fun q h=>(mem q).trans (frame q h)⟩
  · refine ⟨?_,?_,by decide,by simpa using hn,Or.inr (by simp;omega)⟩
    · rw [getWord32_congr _ _ mem,new_header c b 0 _ al room (by decide)];exact read_after_store32 ..
    · intro j hj;have z:j=0:=by omega
      subst j;rw [getWord32_congr _ _ mem,read_after_store32];simp [lane,Nat.mod_eq_of_lt hn]
  · exact ⟨rfl,eb,rfl,rad,digit⟩
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl
#print axioms first_positive
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def nodeChanges : List Reg := [.x21,.x23,.x24,.x25,.x26,.x27,.x29]

private theorem node_body (b top n d : Nat) (lo : 32≤b) (room : b<0xf00000) (al : b%8=0)
    (small : d<36079) (bound : n*36079+d<2^587) (s : MachineState) (bank : Bank b top n s)
    (p : s.pc=(if top=0 then 0x2eb4#64 else 0x2e80#64)) (stk : s.getReg .x2=W (b-32))
    (base : s.getReg .x28=cell b 0) (rad : s.getReg .x20=36079#64) (val : s.getReg .x24=W d) :
    ∃ t k c,Steps signImage s k c t ∧ c≤232 ∧ t.pc=0x2e58#64 ∧
      Bank b (nextTop n 36079 d top) (n*36079+d) t ∧ t.getReg .x21=s.getReg .x21 ∧
      RegsPreserved [.x21,.x24,.x25,.x26,.x27,.x29] s t ∧ MemEqOutside (stackFrame b) s t := by
  by_cases z : top=0
  · subst top;have n0 : n=0:=by have :=bank.fits;simp at this;omega
    subst n
    obtain ⟨t,k,c,T,cost,pc,bank',ret,rt,mt⟩:=push_empty 8 b 36079 d s lo room al (by decide) small
      (by change s.pc=0x2eb4#64;simpa using p) stk base bank.length val (by intro h;contradiction)
    exact ⟨t,k,c,T,by omega,pc,by simpa only [Nat.zero_mul,Nat.zero_add] using bank',ret.node rfl,rt.mono (by decide),mt⟩
  · rw [if_neg z] at p
    obtain ⟨a,A,pa,cnt,ptr,ra,ma⟩:=positive_entry b s lo p stk
    have old:=bank_mem bank ma
    have cur : Cursor (signature 8) b top n 36079 d 0 a := by
      refine ⟨?_,(ra _ (by decide)).trans stk,ptr,cnt,(ra _ (by decide)).trans rad,?_,old.length,?_⟩
      · change a.pc=(if 0<top then 0x2e88#64 else _);rw [if_pos (by omega)];exact pa
      · change a.getReg .x24=W (carry n 36079 d 0)
        rw [show carry n 36079 d 0=d by simp [carry,Nat.mod_one]];exact (ra _ (by decide)).trans val
      · intro j hj;simpa only [Nat.not_lt_zero,if_false] using old.cells j hj
    obtain ⟨t,k,c,T,cost,pc,bank',ret,rt,mt⟩:=push_pos 8 b top n 36079 d a lo room al old (by omega) (by decide)
      small bound cur ((ra _ (by decide)).trans base)
    refine ⟨t,2+k,2+c,A.trans T,by omega,pc,bank',(ret.node rfl).trans (ra _ (by decide)),
      ra.trans rt (by decide) (by decide),fun q h=>(mt q h).trans (ma q)⟩

theorem node_step (g : Fin 5) (k : Fin 37) (pos : 0<k.val) (b top n d : Nat)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (small : d<36079) (bound : n*36079+d<2^587)
    (s : MachineState) (bank : Bank b top n s) (p : s.pc=0x2e64#64)
    (stk : s.getReg .x2=W (b-32)) (high : s.getReg .x31=W (b+116)) (base : s.getReg .x28=cell b 0)
    (rad : s.getReg .x20=36079#64) (ix : s.getReg .x22=offsetIndex g) (k21 : s.getReg .x21=W k.val) (k23 : s.getReg .x23=W k.val)
    (digit : s.getWord32 (highAddr b (36*g.val+(k.val-1)))=.ofNat 32 d) :
    ∃ t steps cycles,Steps signImage s steps cycles t ∧ cycles≤242 ∧
      t.pc=(if k.val=1 then 0x2ed4#64 else 0x2e64#64) ∧ Bank b (nextTop n 36079 d top) (n*36079+d) t ∧
      t.getReg .x21=W (k.val-1) ∧ t.getReg .x23=W (k.val-1) ∧
      RegsPreserved nodeChanges s t ∧ MemEqOutside (stackFrame b) s t := by
  obtain ⟨a,A,pa,va,ra,ma⟩:=select g k pos b top n d s lo room al bank small p stk high ix k21 digit
  obtain ⟨u,n1,c1,U,price,pu,newBank,hold,ru,mu⟩:=node_body b top n d lo room al small bound a (bank_mem bank ma) pa
    ((ra _ (by decide)).trans stk) ((ra _ (by decide)).trans base) ((ra _ (by decide)).trans rad) va
  obtain ⟨t,T,pt,t21,t23,rt,mt⟩:=advance g k pos u pu (hold.trans ((ra _ (by decide)).trans k21))
    ((ru _ (by decide)).trans ((ra _ (by decide)).trans k23))
  have before:RegsPreserved nodeChanges s u:=ra.trans ru (by decide) (by decide)
  exact ⟨t,7+n1+3,7+c1+3,(A.trans U).trans T,by omega,pt,bank_mem newBank mt,t21,t23,
    before.trans rt (by decide) (by decide),fun q h=>(mt q).trans ((mu q h).trans (ma q))⟩
#print axioms node_step
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def highs (b : Nat) (m : Material) (s : MachineState) := ∀ j<173,s.getWord32 (highAddr b j)=.ofNat 32 (hi m j)

theorem highs_stack {b : Nat} {s t : MachineState} {m : Material} (room : b<0xf00000) (old : highs b m s)
    (f : MemEqOutside (stackFrame b) s t) : highs b m t := by
  intro j hj
  apply Eq.trans _ (old j hj)
  unfold MachineState.getWord32
  rw [f];intro rng hr;rcases List.mem_singleton.mp hr with rfl
  right;dsimp only;rw [alignToDword_toNat];simp only [highAddr,BitVec.toNat_ofNat];omega

theorem node_loop (r : Bool) (m : Material) (valid : Valid r m) (g : Fin 5) (b : Nat)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (k top : Nat) (positive : 0<k) (range : k≤nodeCount g)
    (s : MachineState) (p : s.pc=0x2e64#64) (bank : Bank b top (suffix r m g k) s)
    (stk : s.getReg .x2=W (b-32)) (high : s.getReg .x31=W (b+116)) (base : s.getReg .x28=cell b 0)
    (rad : s.getReg .x20=36079#64) (index : s.getReg .x22=offsetIndex g) (k21 : s.getReg .x21=W k)
    (k23 : s.getReg .x23=W k) (digits : highs b m s) :
    ∃ t n c outTop,Steps signImage s n c t ∧ c≤242*k ∧ t.pc=0x2ed4#64 ∧
      Bank b outTop (plane r m (g.val+5)) t ∧ RegsPreserved nodeChanges s t ∧ MemEqOutside (stackFrame b) s t := by
  induction k generalizing s top with
  | zero => omega
  | succ k ih =>
    have active : k<nodeCount g := by omega
    obtain ⟨R,D,L,J⟩:=ordinary r m g k active
    have digit:=hi_bound valid _ J
    have eq:=suffix_next r m g k L
    rw [R,D] at eq
    have fit : suffix r m g (k+1)*36079+hi m (36*g.val+k)<2^587 := eq ▸ suffix_small valid g k (by omega)
    have cap : nodeCount g≤36 := by unfold nodeCount;split <;>decide
    let j : Fin 37:=⟨k+1,by omega⟩
    obtain ⟨u,n,c,U,fee,pu,bank',u21,u23,ru,mu⟩:=node_step g j (by dsimp [j];omega)
      b top (suffix r m g (k+1)) (hi m (36*g.val+k)) lo room al digit fit s bank p stk high base rad index k21 k23 (digits _ J)
    rw [eq] at bank'
    change u.pc=(if k+1=1 then 0x2ed4#64 else 0x2e64#64) at pu
    by_cases zero : k=0
    · subst k
      rw [if_pos (by decide)] at pu
      rw [final_value] at bank'
      exact ⟨u,n,c,_,U,by omega,pu,bank',ru,mu⟩
    · rw [if_neg (by omega)] at pu
      obtain ⟨t,n',c',last,V,feeV,pt,bankT,rt,mt⟩:=
        ih (nextTop (suffix r m g (k+1)) 36079 (hi m (36*g.val+k)) top) (by omega) (by omega) u pu bank'
          ((ru _ (by decide)).trans stk) ((ru _ (by decide)).trans high) ((ru _ (by decide)).trans base)
          ((ru _ (by decide)).trans rad) ((ru _ (by decide)).trans index) u21 u23 (highs_stack room digits mu)
      exact ⟨t,n+n',c+c',last,U.trans V,by omega,pt,bankT,fun k h=>(rt k h).trans (ru k h),mu.trans mt⟩
#print axioms node_loop
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV Push Block
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem reset (g : Fin 5) (b : Nat) (s : MachineState) (p : s.pc=0x2b70#64)
    (lo : 32≤b) (room : b<0xf00000) (al : b%8=0) (stk : s.getReg .x2=W (b-32))
    (ix : s.getReg .x12=W g.val) (four : s.getReg .x7=4#64) :
    ∃ t,Steps signImage s 3 3 t ∧ t.pc=(if g.val=4 then 0x2b7c#64 else 0x2e44#64) ∧ Bank b 0 0 t ∧
      t.getReg .x21=36#64 ∧ RegsPreserved [.x21] s t ∧ MemEqOutside (stackFrame b) s t := by
  let a:=b2b70 s
  let t:=b2b74 a
  have addr : s.getReg .x2+112#64=topCell b := by rw [stk];exact header_at b lo
  have A:=b2b70_steps s p (show accessValid (s.getReg .x2+112#64) 4=true by rw [addr];exact top_valid b al room)
  have T:=b2b74_steps a (by change s.pc+4=_;rw [p];rfl) (by trivial)
  have mem : ∀q,t.getMem q=(s.setWord32 (topCell b) 0).getMem q := by
    intro q;change (s.setWord32 (s.getReg .x2+112#64) 0).getMem q=_;rw [addr]
  have F := store_length_frame b room al s (0#32)
  have test : ∀j : Fin 5,(W j.val != 4#64)=decide (j.val≠4) := by decide +kernel
  refine ⟨t,A.trans T,?_,⟨(getWord32_congr _ _ mem _).trans (read_after_store32 ..),fun j hj=>by omega,
    by decide,by decide,Or.inl rfl⟩,rfl,?_,fun q h=>(mem q).trans (F q h)⟩
  · change (if (s.getReg .x12 != s.getReg .x7) then 0x2e44#64 else 0x2b7c#64)=_
    rw [ix,four,test];by_cases z:g.val=4 <;>simp [z]
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl

theorem group_advance (g : Fin 5) (s : MachineState) (p : s.pc=0x2b64#64)
    (ix : s.getReg .x12=W g.val) :
    ∃t,Steps signImage s 3 3 t ∧ t.pc=(if g.val=4 then 0x2fc4#64 else 0x2b70#64) ∧
      t.getReg .x12=W (g.val+1) ∧ RegsPreserved [.x12,.x29] s t ∧ ∀q,t.getMem q=s.getMem q := by
  let t:=b2b64 s
  have tab : ∀i : Fin 5,BinOp.eval (.w .add) (W i.val) 1#64=W (i.val+1) ∧
      (W (i.val+1)==5#64)=decide (i.val=4) := by decide +kernel
  obtain ⟨add,cmp⟩:=tab g
  have val : t.getReg .x12=W (g.val+1) := by change BinOp.eval (.w .add) (s.getReg .x12) 1#64=_;rw [ix,add]
  refine ⟨t,b2b64_steps s p (by trivial),?_,val,?_,fun _=>rfl⟩
  · change (if (t.getReg .x12==5#64) then 0x2fc4#64 else 0x2b70#64)=_
    rw [val,cmp];simp
  · intro j h;cases j <;> first | exact False.elim (h (by decide)) | rfl
#print axioms reset
#print axioms group_advance
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire.RV F5Caps2833.Wire.Pass
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

def addr (b i : Nat) : Word := .ofNat 64 (b+4*i)
abbrev clobs : List Reg := [.x11,.x12,.x16,.x17]
theorem branch_mem (u : MachineState) (a : Word) : (WireSaltStart.limbBranchState u).getMem a=u.getMem a := rfl
theorem branch_reg (u : MachineState) (r : Reg) : (WireSaltStart.limbBranchState u).getReg r=u.getReg r := by cases r <;> rfl

theorem add_pointer (b n : Nat) (lo : 4≤b) : BitVec.ofNat 64 (b-4)+BitVec.ofNat 64 (4*(n+1))=addr b n := by
  rw [←BitVec.ofNat_add];unfold addr;congr 1;omega

theorem previous_count (n : Nat) : (BitVec.ofNat 64 (4*(n+1))-4)=BitVec.ofNat 64 (4*n) := by
  rw [show 4*(n+1)=4*n+4 by omega,BitVec.ofNat_add];simp

theorem carry_nat (c : Nat) (hc : c<R) : (BitVec.ofNat 64 c).toNat=c :=
  Nat.mod_eq_of_lt (hc.trans (by decide : R<2^64))

theorem clean_addr {b i : Nat} (hb : b<0xf00000) (hi : i<18) : (addr b i).toNat=b+4*i :=
  scratchWord b i hb (by omega)

theorem branch_pc (u : MachineState) (n : Nat) (hn : n<18) (cnt : u.getReg .x12=BitVec.ofNat 64 (4*n)) :
    (WireSaltStart.limbBranchState u).pc=(if n=0 then 0x1e94#64 else 0x1e68#64) := by
  rw [WireSaltStart.limbBranch_pc,cnt]
  by_cases z : n=0
  · subst n;rfl
  · have nz : BitVec.ofNat 64 (4*n) ≠ 0 := by
      intro h;have e:=congrArg BitVec.toNat h;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 4*n<2^64)] at e;change 4*n=0 at e;omega
    rw [if_neg z,if_neg nz]

theorem one_store_frame (b i : Nat) (al : b%8=0) (room : b<0xf00000) (hi : i<18) (s : MachineState) (v : BitVec 32) :
    MemEqOutside [(b,b+72)] s (s.setWord32 (addr b i) v) := by
  intro a ha;unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro eq;have e:=congrArg BitVec.toNat eq;rw [alignToDword_toNat,clean_addr room hi] at e
  have h:=ha (b,b+72) (by simp);simp only at h;omega
end ShrincsGolfCandidate.Caps2833.WirePass
end
