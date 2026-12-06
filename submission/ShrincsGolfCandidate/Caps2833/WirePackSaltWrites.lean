import ShrincsGolfCandidate.Caps2833.WirePackProof.Body00
import ShrincsGolfCandidate.Caps2833.WirePutImages
import ShrincsGolfCandidate.Caps2833.WirePackNodeSuffix
import ShrincsGolfCandidate.Caps2833.WirePackSimplexSegments
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.Verify.Code

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def saltRegs : List Reg := [.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30]

theorem salt_writes (s : MachineState) (r : Bool) (m : Material) (msk : Mask)
    (pc : s.pc=0x2948#64) (aligned : accessValid (s.getReg .x2+8#64) 8=true)
    (base : s.getMem (s.getReg .x2+8#64)=0xa07#64)
    (valid : Valid r m) (salt : saltAt s m.salt) (prior : emitted s (encode r m) msk) :
    ∃ t k m', Steps signImage s k k t ∧ k≤253 ∧ t.pc=0x2a0c#64 ∧ t.getReg .x30=0xa07#64 ∧
       emitted t (encode r m) m' ∧ includesMask msk m' ∧ covers m' 19648 112 ∧
       RegsPreserved saltRegs s t ∧ MemEqOutside [(80,2920)] s t := by
  let a:=b2948 s
  have ⟨low,high⟩:=salt_words s r m valid salt
  have valid1 : accessValid (s.getMem (s.getReg .x2+8#64)+1689#64) 8=true := by rw [base];decide
  have S:=b2948_steps s pc (by
    simp only [Result.obligs,b2948Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    exact ⟨valid1,aligned⟩)
  have Val : a.getReg .x12=s.getMem 0x10a0#64 := by
    change s.getMem (s.getMem (s.getReg .x2+8#64)+1689#64)=_
    rw [base]
    rfl
  have cur : Cursor (controller 4).config (encode r m) msk 19648 64 a :=
    ⟨rfl,rfl,rfl,Val.symm ▸ low,rfl,rfl,output_mem prior (fun _=>rfl)⟩
  obtain ⟨b,k,m1,run1,cost1,at1,more,span,reg1,frame1⟩:=run 4 a _ _ 19648 64 (by decide) (by decide) cur
  have ptr : b.getReg .x30=0xa07#64 := (reg1 _ (by decide)).trans base
  let c:=b29ac b
  have B:=b29ac_steps b (show b.pc=0x29ac#64 from at1.pc) (by
    simp only [Result.obligs,b29acSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    rw [ptr];decide)
  have Val2 : c.getReg .x12=s.getMem 0x10a8#64 := by
    change b.getMem (b.getReg .x30+1697#64)=_
    rw [ptr];change b.getMem 0x10a8#64=_
    exact frame1 _ (by intro rng hr;rcases List.mem_singleton.mp hr with rfl;right;decide)
  have cur2 : Cursor (controller 5).config (encode r m) m1 19712 48 c :=
    ⟨rfl,rfl,rfl,Val2.symm ▸ high,rfl,rfl,output_mem at1.output (fun _=>rfl)⟩
  obtain ⟨t,k2,m2,run2,cost2,at2,more2,span2,reg2,frame2⟩:=run 5 c _ _ 19712 48 (by decide) (by decide) cur2
  change k≤17*8 at cost1
  change k2≤17*6 at cost2
  refine ⟨t,8+k+7+k2,m2,((S.trans run1).trans B).trans run2,by omega,at2.pc,(reg2 _ (by decide)).trans ptr,
    at2.output,fun i h=>more2 i (more i h),covers_join (covers_more span more2) span2,?_,?_⟩
  · intro j h
    have old (a : List Reg) (inside : ∀j : Reg,j∈a → j∈saltRegs) : j∉a := fun e=>h (inside j e)
    have ca : c.getReg j=b.getReg j := by cases j <;> first | exact False.elim (h (by decide)) | rfl
    have as' : a.getReg j=s.getReg j := by cases j <;> first | exact False.elim (h (by decide)) | rfl
    exact (reg2 j (old _ (by decide))).trans (ca.trans ((reg1 j (old _ (by decide))).trans as'))
  · intro q oq;exact (frame2 q oq).trans (frame1 q oq)
#print axioms salt_writes
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePack F5Caps2833.Wire
set_option autoImplicit false
set_option maxHeartbeats 450000
/-- Zero bits already have their final contents after the signer's initial memset. -/
def zeroFill (raw : Raw) (m : Mask) : Mask := fun i=>m i ||| ~~~(targetByte raw i)

theorem zeroFill_output {s : MachineState} {raw : Raw} {m : Mask}
    (prior : emitted s raw m) : emitted s raw (zeroFill raw m) := by
  intro i
  rw [prior,zeroFill]
  generalize targetByte raw i=x
  generalize m i=y
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hj,decide_true,Bool.true_and]
  cases x.getLsbD j <;> simp

theorem zeroFill_more (raw : Raw) (m : Mask) : includesMask m (zeroFill raw m) := by
  intro k h
  simp only [has,zeroFill,BitVec.getLsbD_or] at h ⊢
  simp [h]

theorem zeroFill_covers (raw : Raw) (m : Mask) (pos n : Nat)
    (blank : ∀j<n,raw.getLsbD (pos+j)=false) : covers (zeroFill raw m) pos n := by
  intro k lo hi
  have B:=blank (k.val-pos) (by omega)
  rw [show pos+(k.val-pos)=k.val by omega] at B
  have off : k.val%8<8 := Nat.mod_lt _ (by decide)
  have addr : 8*(index k k.isLt).val+k.val%8=k.val := by change 8*(k.val/8)+k.val%8=k.val;omega
  simp [has,zeroFill,targetByte,off,addr]
  right;simpa [BitVec.getLsbD_eq_getElem,k.isLt] using B

#print axioms zeroFill_output
#print axioms zeroFill_covers
end ShrincsGolfCandidate.Caps2833.WirePut
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv WirePath
open F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def forest50 : Block := ⟨10348#64,[0xfa6664e3#32]⟩
theorem forest50_code : CodeAt verifyImage forest50.pc forest50.code := Verify.Code.codeAt 1563 forest50.code (by decide) (by decide +kernel)
def upper86 : Block := ⟨10352#64,[0x01e67a63#32]⟩
theorem upper86_code : CodeAt verifyImage upper86.pc upper86.code := Verify.Code.codeAt 1564 upper86.code (by decide) (by decide +kernel)
def fslot : Block := ⟨10260#64,[0x02e60433#32,0x00740433#32,0x00e00493#32]⟩
theorem fslot_code : CodeAt verifyImage fslot.pc fslot.code := Verify.Code.codeAt 1541 fslot.code (by decide) (by decide +kernel)
def wslot : Block := ⟨10356#64,[0x02e60433#32,0x01f40433#32,0x00100493#32,0xfa1ff06f#32]⟩
theorem wslot_code : CodeAt verifyImage wslot.pc wslot.code := Verify.Code.codeAt 1565 wslot.code (by decide) (by decide +kernel)
def hslot : Block := ⟨10372#64,[0x00050413#32,0x00d87463#32]⟩
theorem hslot_code : CodeAt verifyImage hslot.pc hslot.code := Verify.Code.codeAt 1569 hslot.code (by decide) (by decide +kernel)
def openSlot : Block := ⟨10380#64,[0x4b03841b#32]⟩
theorem openSlot_code : CodeAt verifyImage openSlot.pc openSlot.code := Verify.Code.codeAt 1571 openSlot.code (by decide) (by decide +kernel)
def finishSlot : Block := ⟨10384#64,[0x00540433#32,0x00f634b3#32,0x409004bb#32,0x00d4f493#32,0xf81ff06f#32]⟩
theorem finishSlot_code : CodeAt verifyImage finishSlot.pc finishSlot.code := Verify.Code.codeAt 1572 finishSlot.code (by decide) (by decide +kernel)

def blocks (r : Bool) (i : Nat) := if i<50 then [forest50,fslot] else if i<136 then [forest50,upper86,wslot]
  else [forest50,upper86,hslot]++(if i<138+routeN r then [openSlot] else [])++[finishSlot]

theorem code (r : Bool) (i : Nat) (q : Block) (h : q∈blocks r i) : CodeAt verifyImage q.pc q.code := by
  have cases' : q=forest50 ∨ q=upper86 ∨ q=fslot ∨ q=wslot ∨ q=hslot ∨ q=openSlot ∨ q=finishSlot := by
    by_cases a : i<50 <;> by_cases b : i<136 <;> by_cases c : i<138+routeN r <;> simp [blocks,a,b,c] at h <;> tauto
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forest50_code
  · exact upper86_code
  · exact fslot_code
  · exact wslot_code
  · exact hslot_code
  · exact openSlot_code
  · exact finishSlot_code

def start (r : Bool) (i : Nat) : SymState := {SymState.init with regs := { RegFile.init with
  r5 := .c ((.ofNat 64 (24*i):Word)-3264), r6:=.c 50, r7:=.c 0x190000,
  r10:=.c (0x11c00#64-.ofNat 64 (24*(2+routeN r))), r12:=.c (.ofNat 64 i),
  r13:=.c (.ofNat 64 (2+routeN r)), r14:=.c 24, r15:=.c (.ofNat 64 (138+routeN r)),
  r16:=.c ((.ofNat 64 i:Word)-136), r30:=.c 136,r31:=.c 0x10b50}}

def others : List Reg := [.x0,.x1,.x2,.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]
def valid (r : Bool) (i : Nat) (t : Chain) :=
  t.guards.all WireRows.guardOK && (t.st.regs.r8.beq (.c (.ofNat 64 (slot r i)))) &&
  (t.st.regs.r9.beq (.c (.ofNat 64 (shift r i)))) && t.st.mem.isEmpty && t.st.obl.isEmpty &&
  (others.all (fun reg=>(t.st.regs.get reg).beq ((start r i).regs.get reg))) && decide (t.steps≤10 ∧ t.cycles≤10)

def check (r : Bool) (i : Nat) : Bool := match walk {} 0x2820 (blocks r i) (start r i) with
  | none => false
  | some t => valid r i t

theorem other (reg : Reg) (h : reg ∉ [.x8,.x9]) : reg∈others := by
  cases reg <;> first | decide | exact (h (by decide)).elim

theorem certified (r : Bool) (i : Nat) (s : MachineState) (ok : check r i=true) :
  let u := (start r i).toState s 0x286c
  ∃ (t : MachineState) (k c : Nat), Steps verifyImage u k c t ∧ k≤10 ∧ c≤10 ∧ t.pc=0x2820#64 ∧
    t.getReg .x8=.ofNat 64 (slot r i) ∧ t.getReg .x9=.ofNat 64 (shift r i) ∧
    ShrincsGolfCandidate.F5_2871.Machine.Base.RegsPreserved [.x8,.x9] u t ∧ (∀ a,t.getMem a=s.getMem a) := by
  unfold check at ok
  cases eq:walk {} 0x2820 (blocks r i) (start r i) with
  | none => rw [eq] at ok;cases ok
  | some v =>
    rw [eq] at ok
    simp only [valid,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨guards,a8⟩,a9⟩,memory⟩,ob⟩,otherRegs⟩,k,c⟩:=ok
    have H := (sound {} verifyImage s 0x2820 _ _ _ eq (code r i) (by intro o ho;rw [ob] at ho;cases ho)
      (fun q h=>WireRows.guard_sound (List.all_eq_true.mp guards q h) s)).1
    have ep : next 0x2820 (blocks r i)=0x286c#64 := by
      by_cases a : i<50 <;> by_cases b : i<136 <;> by_cases c : i<138+routeN r <;> simp [blocks,a,b,c,next,forest50]
    rw [ep] at H
    refine ⟨_,_,_,H,k,c,rfl,?_,?_,?_,?_⟩
    · change v.st.regs.r8.eval s=_;rw [E.beq_eq a8];rfl
    · change v.st.regs.r9.eval s=_;rw [E.beq_eq a9];rfl
    · intro reg hr
      simp only [SymState.toState_getReg]
      exact congrArg (E.eval s) (E.beq_eq (List.all_eq_true.mp otherRegs reg (other reg hr)))
    · intro a;rw [SymState.toState_getMem,memory];rfl
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
private abbrev w (n : Nat) := BitVec.ofNat 64 n
structure Cursor (r : Bool) (i : Nat) (s : MachineState) : Prop where
  x5 : s.getReg .x5=(w (24*i)-3264)
  x6 : s.getReg .x6=50
  x7 : s.getReg .x7=0x190000
  x10 : s.getReg .x10=(0x11c00#64-w (24*(2+routeN r)))
  x12 : s.getReg .x12=w i
  x13 : s.getReg .x13=w (2+routeN r)
  x14 : s.getReg .x14=24
  x15 : s.getReg .x15=w (138+routeN r)
  x16 : s.getReg .x16=(w i-136)
  x30 : s.getReg .x30=136
  x31 : s.getReg .x31=0x10b50
  src : s.getReg .x17=w (0x1c0008+24*i)
  mask : s.getReg .x28=0xffffffffffffffff#64
  count : s.getReg .x29=172

theorem seed_actual (s : MachineState) (r : Bool) (i : Nat) (p : s.pc=0x286c#64) (c : Cursor r i s) :
    (start r i).toState s 0x286c=s := by
  apply MachineState.ext' (a:=(start r i).toState s 0x286c) (b:=s) ?_ rfl rfl p.symm rfl rfl rfl rfl
  funext reg
  cases reg
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact c.x5.symm
  · exact c.x6.symm
  · exact c.x7.symm
  · rfl
  · rfl
  · exact c.x10.symm
  · rfl
  · exact c.x12.symm
  · exact c.x13.symm
  · exact c.x14.symm
  · exact c.x15.symm
  · exact c.x16.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact c.x30.symm
  · exact c.x31.symm


theorem choose_slot (s : MachineState) (r : Bool) (i : Fin 172) (p : s.pc=0x286c#64) (c : Cursor r i s)
    (checks : check r i=true) :
    ∃ (t : MachineState) (k cost : Nat), Steps verifyImage s k cost t ∧ k≤10 ∧ cost≤10 ∧ t.pc=0x2820#64 ∧
      t.getReg .x8=.ofNat 64 (slot r i) ∧ t.getReg .x9=.ofNat 64 (shift r i) ∧ Cursor r i t ∧
      RegsPreserved [.x8,.x9] s t ∧ ∀ a,t.getMem a=s.getMem a := by
  have h:=certified r i s checks
  dsimp only at h
  rw [seed_actual s r i p c] at h
  obtain ⟨t,k,cost,walk,bk,bc,ep,a8,a9,regs,fr⟩:=h
  refine ⟨t,k,cost,walk,bk,bc,ep,a8,a9,?_,regs,fr⟩
  exact ⟨(regs _ (by decide)).trans c.x5,
    (regs _ (by decide)).trans c.x6,
    (regs _ (by decide)).trans c.x7,
    (regs _ (by decide)).trans c.x10,
    (regs _ (by decide)).trans c.x12,
    (regs _ (by decide)).trans c.x13,
    (regs _ (by decide)).trans c.x14,
    (regs _ (by decide)).trans c.x15,
    (regs _ (by decide)).trans c.x16,
    (regs _ (by decide)).trans c.x30,
    (regs _ (by decide)).trans c.x31,
    (regs _ (by decide)).trans c.src,
    (regs _ (by decide)).trans c.mask,
    (regs _ (by decide)).trans c.count⟩
#print axioms choose_slot
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group0 : ∀ (r : Bool) (i : Fin 16),check r (0+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group1 : ∀ (r : Bool) (i : Fin 16),check r (16+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group2 : ∀ (r : Bool) (i : Fin 16),check r (32+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group3 : ∀ (r : Bool) (i : Fin 16),check r (48+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group4 : ∀ (r : Bool) (i : Fin 16),check r (64+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group5 : ∀ (r : Bool) (i : Fin 16),check r (80+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group6 : ∀ (r : Bool) (i : Fin 16),check r (96+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group7 : ∀ (r : Bool) (i : Fin 16),check r (112+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group8 : ∀ (r : Bool) (i : Fin 16),check r (128+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end

section
namespace ShrincsGolfCandidate.Caps2833.WireRoute
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem group9 : ∀ (r : Bool) (i : Fin 16),check r (144+i.val)=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.WireRoute
end
