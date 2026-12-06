import ShrincsGolfCandidate.Caps2833.WireLowTight15
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.WireRouteRow10
import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.WireLowRow

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WirePut WirePackProof.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def bodyRanges (sp : Nat) : List (Nat×Nat) := [(80,2920),(sp+16,sp+840)]
theorem nodes_setup_frame (s : MachineState) (sp : Nat) (lo : 0xbff000≤sp) (hi : sp≤0xe00000)
    (stack : s.getReg .x2=.ofNat 64 sp) :
    MemEqOutside [(sp+16,sp+32)] s (initNodes s) := by
  intro q hq
  have H:=hq (sp+16,sp+32) (by simp)
  have no (o : Nat) (in1 : 16≤o) (in2 : o<32) : q≠s.getReg .x2+.ofNat 64 o := by
    intro e;have Z:=congrArg BitVec.toNat e
    dsimp only at H
    rw [stack] at Z;simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at Z;omega
  change memEval s b2620Sym.res.st.mem q=_
  simp only [b2620Sym.res,memEval,Addr.eval,E.eval]
  erw [if_neg (no 16 (by decide) (by decide)),if_neg (no 24 (by decide) (by decide))]

theorem material_outside {s t : MachineState} {r : Bool} {m : Material}
    (outside : ∀ a : Nat, 2920≤a → a<0xbff000 → t.getMem (.ofNat 64 a)=s.getMem (.ofNat 64 a))
    (old : outputAt s r m) : outputAt t r m := by
  have move (a v : Nat) (lo : 2920≤a) (hi : a<0xbff000) (input : atWord s a v) : atWord t a v :=
    (outside _ lo hi).trans input
  constructor
  · intro i
    obtain ⟨x,y,q⟩:=old.1 i
    obtain H|H|H:=slot_regions r i <;>
      exact ⟨move _ _ (by omega) (by omega) x,move _ _ (by omega) (by omega) y,move _ _ (by omega) (by omega) q⟩
  · intro i
    have I:=i.isLt
    obtain ⟨x,y,q⟩:=old.2 i
    exact ⟨move _ _ (by omega) (by omega) x,move _ _ (by omega) (by omega) y,move _ _ (by omega) (by omega) q⟩

theorem start_nodes (s : MachineState) (r : Bool) (sp : Nat) (m : Material)
    (range : 0xbff000≤sp ∧ sp≤0xe00000 ∧ sp%8=0) (pc : s.pc=0x2620#64)
    (stack : s.getReg .x2=.ofNat 64 sp) (route : s.getReg .x9=.ofNat 64 (routeN r))
    (valid : Valid r m) (data : outputAt s r m) (zero : emitted s (encode r m) (fun _=>0)) :
    ∃ t n c m', Steps signImage s n c t ∧ c≤49737 ∧ NodesAt r sp m 172 m' t ∧
      t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧ t.getReg .x9=s.getReg .x9 ∧
      MemEqOutside (bodyRanges sp) s t := by
  let a:=initNodes s
  obtain ⟨L,H,A⟩:=range
  have spN : (s.getReg .x2).toNat=sp := by rw [stack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have first:=init_node_steps s pc (by rw [spN];exact ⟨A,L,H⟩)
  obtain ⟨ap,ai,aconst⟩:=init_node_control s r route
  rw [stack] at aconst
  have mem:=nodes_setup_frame s sp L H stack
  have cur : NodesAt r sp m 0 (fun _=>0) a := by
    refine ⟨ap,ai,aconst,material_outside (fun q lo hi=>mem _ ?_) data,?_,?_,?_,?_⟩
    · intro rng hr;rcases List.mem_singleton.mp hr with rfl
      left;dsimp only;simp only [BitVec.toNat_ofNat];omega
    · intro j pos le;omega
    · apply emitted_of_byte_frame zero
      intro j;unfold MachineState.getByte;rw [mem]
      intro rng hr;rcases List.mem_singleton.mp hr with rfl
      left;dsimp only;have J:=j.isLt
      simp only [alignToDword_toNat,wireAddress,BitVec.toNat_ofNat];omega
    · intro i _ hi;omega
    · intro i lo hi;omega
  obtain ⟨t,n,c,m2,run,cost,finalState,_,regs,frame⟩:=nodes_loop a r sp m 0 172 ⟨L,H,A⟩ valid rfl _ cur
  refine ⟨t,26+n,29+c,m2,first.trans run,by omega,finalState,regs _ (by decide),regs _ (by decide),
    regs _ (by decide),?_⟩
  intro q out
  have wire:=out (80,2920) (by simp [bodyRanges])
  have work:=out (sp+16,sp+840) (by simp [bodyRanges])
  dsimp only at work
  refine (frame q (fun rng hr=>?_)).trans (mem q (fun rng hr=>?_))
  · simp only [nodeRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl;exact wire
    dsimp only;omega
  · rcases List.mem_singleton.mp hr with rfl;dsimp only;omega
#print axioms start_nodes
end ShrincsGolfCandidate.Caps2833.WirePack
end

section
namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 130000

theorem raw_of_scratch {s t : MachineState} {r : Raw} {b : Nat} (lo : 0x3000≤b) (h : wireAt s r)
    (frame : MemEqOutside [(b,b+80)] s t) : wireAt t r := by
  unfold wireAt at h ⊢
  rw [←h]
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  have range : i<8*2833 := hi
  rw [readBuffer_getLsbD _ _ _ _ range,readBuffer_getLsbD _ _ _ _ range]
  unfold MachineState.getByte
  rw [frame]
  intro q hq
  rcases List.mem_singleton.mp hq with rfl
  left
  rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem scratchWord (b j : Nat) (room : b<0xf00000) (bound : j<20) :
    (BitVec.ofNat 64 (b+4*j)).toNat=b+4*j := Nat.mod_eq_of_lt (by omega)

theorem scratch_valid (b j : Nat) (align : b%8=0) (room : b<0xf00000) (bound : j<20) :
    accessValid (.ofNat 64 (b+4*j)) 4=true := by
  simp [accessValid,rangeValid,scratchWord b j room bound,MEMORY_BYTES];omega

theorem scratch_store (b j : Nat) (align : b%8=0) (room : b<0xf00000) (bound : j<20)
    (s : MachineState) (x : BitVec 32) : MemEqOutside [(b,b+80)] s (s.setWord32 (.ofNat 64 (b+4*j)) x) := by
  intro a ha
  unfold MachineState.setWord32
  apply MachineState.getMem_setMem_ne
  intro eq
  have p := congrArg BitVec.toNat eq
  rw [alignToDword_toNat,scratchWord b j room bound] at p
  have no:=ha (b,b+80) (by simp)
  simp only at no
  omega

theorem scratch_other (b j k : Nat) (align : b%8=0) (room : b<0xf00000)
    (hj : j<20) (hk : k<20) (ne : j≠k) (s : MachineState) (x : BitVec 32) :
    (s.setWord32 (.ofNat 64 (b+4*j)) x).getWord32 (.ofNat 64 (b+4*k))=s.getWord32 (.ofNat 64 (b+4*k)) := by
  apply read32_after_distinct
  · rw [scratchWord b j room hj];omega
  · rw [scratchWord b k room hk];omega
  · intro eq;have p:=congrArg BitVec.toNat eq;rw [scratchWord b j room hj,scratchWord b k room hk] at p;omega
end F5Caps2833.Wire.RV
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

def firstWords := baseWords.take 5
def restWords := (baseWords.drop 6).take 8
theorem first_c : CodeAt verifyImage 0x1d8c#64 firstWords := CodeAt.sub baseCode 0 5 (by decide)
theorem rest_c : CodeAt verifyImage 0x1da4#64 restWords := CodeAt.sub baseCode 6 8 (by decide)
shrincs_block firstSym := symRun {} firstWords 0x1d8c 5
shrincs_block restSym := symRun {} restWords 0x1da4 8
abbrev first (s : MachineState) := firstSym.res.toState s
abbrev rest (s : MachineState) := restSym.res.toState s

theorem first_run (s : MachineState) (p : s.pc=0x1d8c#64) : Steps verifyImage s 5 5 (first s) :=
  symRun_sound firstSym first_c s p (by trivial)
theorem rest_run (s : MachineState) (p : s.pc=0x1da4#64) : Steps verifyImage s 8 8 (rest s) :=
  symRun_sound restSym rest_c s p (by trivial)

def frm (s : MachineState) :=
  let u:=first s
  rest ((u.setWord32 (u.getReg .x2+76) ((u.getReg .x12).truncate 32)).setPC 0x1da4)

end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

private theorem same_store (s t : MachineState) (eq : ∀ a,t.getMem a=s.getMem a)
    (a : Word) (v : BitVec 32) (other : Word) : (t.setWord32 a v).getMem other=(s.setWord32 a v).getMem other := by
  unfold MachineState.setWord32
  by_cases h : other=alignToDword a
  · subst other;rw [MachineState.getMem_setMem_eq,MachineState.getMem_setMem_eq,eq]
  · rw [MachineState.getMem_setMem_ne,MachineState.getMem_setMem_ne,eq] <;> first | exact h | exact Ne.symm h

theorem frm_mem (s : MachineState) (a : Word) : (frm s).getMem a=
    (s.setWord32 ((s.getReg .x2+0xffffffffffffffb0#64)+76) 18).getMem a := by
  have mr (t : MachineState) : (rest t).getMem a=t.getMem a := rfl
  have mf (a : Word) : (first s).getMem a=s.getMem a := rfl
  have sp : (first s).getReg .x2=s.getReg .x2+0xffffffffffffffb0#64 := rfl
  have count : ((first s).getReg .x12).truncate 32=18 := rfl
  unfold frm
  rw [mr,MachineState.getMem_setPC,sp,count,same_store s _ mf]

private theorem after_sw (s : MachineState) (a : Word) (v : BitVec 32) (pc : Word) (r : Reg) :
    ((s.setWord32 a v).setPC pc).getReg r=s.getReg r := rfl

theorem frm_registers (s : MachineState) :
    (frm s).pc=0x1e00#64 ∧ (frm s).getReg .x2=s.getReg .x2+0xffffffffffffffb0#64 ∧
    (frm s).getReg .x10=0xb60#64 ∧ (frm s).getReg .x11=0 ∧
    (frm s).getReg .x12=s.getReg .x2+0xffffffffffffffb0#64 ∧ (frm s).getReg .x13=545 ∧
    (frm s).getReg .x14=19897 ∧ (frm s).getReg .x15=354 ∧ (frm s).getReg .x16=65 ∧
    (frm s).getReg .x17=0xffffffffffffffff#64 := by
  simp only [frm,rest,first,Result.toState_pc,Result.toState_getReg,firstSym.res,restSym.res,RegFile.get,E.eval,BinOp.eval,after_sw]
  repeat' constructor <;> first | rfl | decide +kernel

end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192

theorem frm_run (s : MachineState) (p : s.pc=0x1d8c#64) (st : stackOK s) : Steps verifyImage s 14 14 (frm s) := by
  obtain ⟨al,lo,hi,_⟩:=st
  obtain ⟨sp,alg,_,bound⟩:=sp_math _ al lo hi
  let u:=first s
  have ss:=first_run s p
  have adr : u.getReg .x2+76=BitVec.ofNat 64 ((s.getReg .x2).toNat-80+4*19) := by
    change (s.getReg .x2+0xffffffffffffffb0#64)+76=_
    rw [sp];bv_omega
  have valid : accessValid (u.getReg .x2+76) 4=true := by rw [adr];exact scratch_valid _ _ alg bound (by decide)
  have hf : fetch verifyImage u=some (.base (.SW .x2 .x12 76)):=
    (CodeAt.fetch_at baseCode 5 0x04c12623#32 rfl u rfl).trans rfl
  have he : ordinaryStep u (.base (.SW .x2 .x12 76))=some ((u.setWord32 (u.getReg .x2+76)
      ((u.getReg .x12).truncate 32)).setPC 0x1da4) :=
    WireOps.sw u _ .x2 .x12 76 0x1da4 rfl rfl valid
  have sw:= (Steps.step hf he (Steps.refl _)).of_eq (show (0+1:Nat)=1 from rfl) (show (instructionCycles (.base (.SW .x2 .x12 76))+0:Nat)=1 by decide)
  exact (ss.trans sw).trans (rest_run _ rfl)

end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section

end

section
namespace ShrincsGolfCandidate.Caps2833.WireFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireRows
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

abbrev dest (b i : Nat) : Word := .ofNat 64 (b+4*i)
abbrev changing : List Reg := [.x5,.x6,.x7,.x11,.x12,.x13,.x14,.x28,.x29]
def after (s : MachineState) :=
  let t:=maskState s
  let u:=(t.setWord32 (t.getReg .x12) ((t.getReg .x5).truncate 32)).setPC 0x1de8
  let v:=(u.setReg .x5 ((u.getWord32 (u.getReg .x2+76)).zeroExtend 64)).setPC 0x1dec
  advanceState v

def FillInv (r : Raw) (b i : Nat) (s : MachineState) : Prop :=
  s.pc=(if i=18 then 0x1e48#64 else 0x1e00#64) ∧ s.getReg .x2=.ofNat 64 b ∧
  s.getReg .x11=.ofNat 64 i ∧ s.getReg .x12=dest b i ∧
  (i<18 → s.getReg .x13=.ofNat 64 (545-32*i)) ∧ s.getReg .x14=.ofNat 64 (19897+32*i) ∧
  s.getReg .x15=354 ∧ s.getReg .x16=65 ∧ s.getReg .x17=0xffffffffffffffff#64 ∧
  s.getWord32 (dest b 19)=18 ∧ (∀ j < i,(s.getWord32 (dest b j)).toNat=saltGroup r/(2^32)^j%2^32) ∧ wireAt s r ∧ (i=18 → s.getReg .x5=18)

theorem after_steps (s : MachineState) (p : s.pc=0x1dd8#64)
    (ok : accessValid (s.getReg .x12) 4=true) (header : accessValid (s.getReg .x2+76) 4=true) :
    Steps verifyImage s 10 10 (after s) := by
  let t:=maskState s
  let u:=(t.setWord32 (t.getReg .x12) ((t.getReg .x5).truncate 32)).setPC 0x1de8
  let v:=(u.setReg .x5 ((u.getWord32 (u.getReg .x2+76)).zeroExtend 64)).setPC 0x1dec
  have h:=mask_steps s p
  have h1:=commit_word t rfl ok
  have h2:=load_count u rfl header
  have h3:=advance_steps v rfl
  exact ((h.trans h1).trans h2).trans h3

theorem result_digit (i : Nat) (hi : i<18) (s : MachineState) (d : Word)
    (src : s.getReg .x6=d) (n : s.getReg .x5=.ofNat 64 (need i)) (neg : s.getReg .x17=0xffffffffffffffff#64) :
    ((maskState s).getReg .x5).truncate 32=masked d (need i) := by
  simp only [maskState,Result.toState_getReg,maskSym.res,RegFile.get,E.eval,BinOp.eval,src,n,neg]
  by_cases z : i=17
  · subst i;rfl
  · rw [show need i=32 by unfold need;omega];rfl

theorem after_keep (s : MachineState) : RegsPreserved changing s (after s) := by
  intro r hr
  cases r <;> first | exact (hr (by decide)).elim | rfl

theorem width_next (i : Nat) (hi : i+1<18) (s : MachineState) (h : s.getReg .x13=.ofNat 64 (545-32*i)) :
    (after s).getReg .x13=.ofNat 64 (545-32*(i+1)) := by
  simp only [after,advanceState,Result.toState_getReg,advanceSym.res,RegFile.get,E.eval,BinOp.eval]
  change (wordResult .add ((s.getReg .x13).truncate 32) 0xffffffe0#32).signExtend 64=_
  rw [h]
  have upper : i≤16 := by omega
  interval_cases i <;> rfl

theorem after_mem (s : MachineState) (a : Word) : (after s).getMem a=
    (s.setWord32 (s.getReg .x12) (((maskState s).getReg .x5).truncate 32)).getMem a := rfl

theorem after_others (s : MachineState) : (after s).getReg .x11=s.getReg .x11+1 ∧
    (after s).getReg .x12=s.getReg .x12+4 ∧ (after s).getReg .x14=s.getReg .x14+32 := ⟨rfl,rfl,rfl⟩

#print axioms after_steps
end ShrincsGolfCandidate.Caps2833.WireFill
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireRows
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem one (b : Nat) (align : b%8=0) (lo : 0x3000≤b) (bound : b<0xf00000) (i : Fin 18)
    (read : WordRead i) (s : MachineState) (r : Raw) (inv : FillInv r b i s) :
    ∃ (t : MachineState) (n : Nat), Steps verifyImage s n n t ∧ n≤29 ∧ FillInv r b (i+1 : Nat) t ∧
      RegsPreserved changing s t ∧ MemEqOutside [(b,b+80)] s t := by
  have hi:=i.isLt
  obtain ⟨pc,sp,idx,ptr,wid,off,k15,k16,k17,count,words,raw,_⟩:=inv
  rw [if_neg (by omega)] at pc
  obtain ⟨u,n,st,nn,up,dg,need',regs,mem⟩:=read s ⟨pc,wid hi,off,k15,k16,k17⟩
  have rsp: u.getReg .x2=.ofNat 64 b := (regs _ (by decide)).trans sp
  have rptr: u.getReg .x12=dest b i := (regs _ (by decide)).trans ptr
  have ridx: u.getReg .x11=.ofNat 64 i.val := (regs _ (by decide)).trans idx
  have roff: u.getReg .x14=.ofNat 64 (19897+32*i.val) := (regs _ (by decide)).trans off
  have ha : u.getReg .x2+76=dest b 19 := by rw [rsp];unfold dest;bv_omega
  have h1:=after_steps u up (by rw [rptr];exact scratch_valid b i align bound (by omega)) (by rw [ha];exact scratch_valid b 19 align bound (by decide))
  have wd:=result_digit i hi u _ dg need' ((regs _ (by decide)).trans k17)
  let digit:=(masked (merged s i) (need i))
  have m (a : Word) : (after u).getMem a=(u.setWord32 (dest b i) digit).getMem a := by rw [after_mem,rptr,wd]
  have rq (j : Nat): u.getWord32 (dest b j)=s.getWord32 (dest b j) := getWord32_congr _ _ mem _
  have stable (j : Nat) (hj : j<20) (ne : i.val≠j) : (after u).getWord32 (dest b j)=s.getWord32 (dest b j) := by
    rw [getWord32_congr _ _ m,scratch_other b i j align bound (by omega) hj ne,rq]
  have hd : (after u).getWord32 (dest b 19)=18 := (stable 19 (by decide) (by omega)).trans count
  have atNext : (after u).pc=(if i.val+1=18 then 0x1e48#64 else 0x1e00#64) := by
    unfold after
    apply next_pc _ _ hi
    · exact ridx
    · change ((after u).getWord32 (u.getReg .x2+76)).zeroExtend 64=18#64
      rw [ha,hd];rfl
  have preserved : RegsPreserved changing s (after u) := by
    intro j hj
    exact (after_keep u _ hj).trans (regs _ (by cases j <;> first | decide | exact (hj (by decide)).elim))
  have frame : MemEqOutside [(b,b+80)] s (after u) := by
    intro a ha;rw [m,scratch_store b i align bound (by omega) u digit a ha,mem]
  obtain ⟨j1,pt1,of1⟩:=after_others u
  refine ⟨_,n+10,st.trans h1,by omega,?_,preserved,frame⟩
  refine ⟨atNext,(preserved _ (by decide)).trans sp,?_,?_,?_,?_,(preserved _ (by decide)).trans k15,
    (preserved _ (by decide)).trans k16,(preserved _ (by decide)).trans k17,hd,?_,raw_of_scratch lo raw frame,?_⟩
  · rw [j1,ridx];bv_omega
  · rw [pt1,rptr];unfold dest;bv_omega
  · intro hn;exact width_next i hn u ((regs _ (by decide)).trans (wid hi))
  · rw [of1,roff];bv_omega
  · intro j hj
    by_cases e : j=i.val
    · subst j;rw [getWord32_congr _ _ m,read_after_store32];exact merged_eq raw i
    · rw [stable j (by omega) (Ne.symm e)];exact words j (by omega)
  · intro _
    change ((after u).getWord32 (u.getReg .x2+76)).zeroExtend 64=18#64
    rw [ha,hd];rfl

theorem fill (b : Nat) (align : b%8=0) (lo : 0x3000≤b) (bound : b<0xf00000)
    (reads : ∀ i : Fin 18,WordRead i) (s : MachineState) (r : Raw) (ini : FillInv r b 0 s) :
    ∀ j≤18,∃ (t : MachineState) (n : Nat),Steps verifyImage s n n t ∧ n≤29*j ∧ FillInv r b j t ∧
      RegsPreserved changing s t ∧ MemEqOutside [(b,b+80)] s t := by
  intro j
  induction j with
  | zero => intro _;exact ⟨s,0,Steps.refl _,by decide,ini,RegsPreserved.refl _ _,MemEqOutside.refl _ _⟩
  | succ j ih =>
    intro hj
    obtain ⟨u,k,hk,bk,U,ku,mu⟩:=ih (by omega)
    obtain ⟨t,c,hc,bc,T,ct,mt⟩:=one b align lo bound ⟨j,by omega⟩ (reads _) u r U
    exact ⟨t,k+c,hk.trans hc,by omega,T,(fun a h=>(ct a h).trans (ku a h)),mu.trans mt⟩
end ShrincsGolfCandidate.Caps2833.WireFill
end

section
namespace ShrincsGolfCandidate.Caps2833.WireFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireRows WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
abbrev ourClobbers : List Reg := [.x2,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]

theorem registers_init (s : MachineState) : RegsPreserved ourClobbers s (frm s) := by
  let u:=first s
  let v:=(u.setWord32 (u.getReg .x2+76) ((u.getReg .x12).truncate 32)).setPC 0x1da4
  have a : RegsPreserved ourClobbers s u := SymState.regsPreserved (st:=firstSym.res.st) (by decide) s _
  have b : RegsPreserved ourClobbers v (rest v) := SymState.regsPreserved (st:=restSym.res.st) (by decide) v _
  intro r hr
  exact (b r hr).trans ((show v.getReg r=u.getReg r from rfl).trans (a r hr))

theorem full_fill (s : MachineState) (raw : Raw) (pc : s.pc=0x1d8c#64) (stack : stackOK s) (wr : wireAt s raw) :
  let b := (s.getReg .x2).toNat-80
  ∃ (t : MachineState) (n : Nat),Steps verifyImage s n n t ∧ n≤536 ∧ FillInv raw b 18 t ∧
    t.getReg .x10=0xb60 ∧ RegsPreserved ourClobbers s t ∧ MemEqOutside [(b,b+80)] s t := by
  dsimp only
  let b:=(s.getReg .x2).toNat-80
  have ⟨al,lo,hi,_⟩:=stack
  obtain ⟨sp,alg,blo,room⟩:=sp_math _ al lo hi
  have p:=frm_run s pc stack
  obtain ⟨up,usp,base,z,ptr,wid,off,t15,t16,t17⟩:=frm_registers s
  have address : (s.getReg .x2+0xffffffffffffffb0#64)+76=dest b 19 := by rw [sp];exact (BitVec.ofNat_add (n:=64) (x:=b) (y:=76)).symm
  have mem (a : Word) : (frm s).getMem a=(s.setWord32 (dest b 19) 18).getMem a := by rw [frm_mem,address]
  have frame : MemEqOutside [(b,b+80)] s (frm s) := fun a ha=>(mem a).trans (scratch_store b 19 alg room (by decide) s _ a ha)
  have h18 : (frm s).getWord32 (dest b 19)=18 := by rw [getWord32_congr _ _ mem,read_after_store32]
  have fst : FillInv raw b 0 (frm s) := ⟨up,usp.trans sp,z,ptr.trans sp,fun _=>wid,off,t15,t16,t17,h18,
    fun j hj=>(Nat.not_lt_zero j hj).elim,raw_of_scratch blo wr frame,fun no=>by contradiction⟩
  obtain ⟨t,n,run,bound,inv,rs,fr⟩:=fill b alg blo room allRead (frm s) raw fst 18 (by decide)
  refine ⟨t,14+n,p.trans run,Nat.add_le_add_left bound 14,inv,(rs _ (by decide)).trans base,?_,frame.trans fr⟩
  intro j hj
  exact (rs j (by cases j <;> first | decide | exact (hj (by decide)).elim)).trans (registers_init s j hj)
end ShrincsGolfCandidate.Caps2833.WireFill
end

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

private def ptrWords : List (BitVec 32) := [0x00dc87b3,0x00d7f7b3,0x033787b3,0x014787b3]
private theorem ptrCode : CodeAt verifyImage 0x21dc#64 ptrWords := Verify.Code.codeAt 1143 _ (by decide) (by decide +kernel)
shrincs_block ptrSym := symRun {} ptrWords 0x21dc 4
private theorem putCode : CodeAt verifyImage 0x21ec#64 [0x01c7a823] := Verify.Code.codeAt 1147 _ (by decide) (by decide +kernel)
private theorem jumpCode : CodeAt verifyImage 0x21f0#64 [0x0500006f] := Verify.Code.codeAt 1148 _ (by decide) (by decide +kernel)
shrincs_block jumpSym := symRun {} [0x0500006f] 0x21f0 1

private theorem index_mask (i : Fin 172) :
    (BitVec.ofNat 64 (i.val+1)+0xffffffff#64) &&& 0xffffffff#64=BitVec.ofNat 64 i.val := by
  have H:=i.isLt
  have a : (BitVec.ofNat 64 (i.val+1)+0xffffffff#64)=BitVec.ofNat 64 (i.val+2^32) := by bv_omega
  rw [a]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i.val+2^32<2^64),
    Nat.mod_eq_of_lt (by omega : i.val<2^64)]
  change ((i.val+2^32) &&& (2^32-1))=i.val
  rw [Nat.and_two_pow_sub_one_eq_mod];omega

theorem store_low (s : MachineState) (i : Fin 172) (pc : s.pc=0x21dc#64) (idx : s.getReg .x25=BitVec.ofNat 64 (i.val+1))
    (msk : s.getReg .x13=0xffffffff) (stride : s.getReg .x19=24) (area : s.getReg .x20=0x1c0000) :
    ∃ t,Steps verifyImage s 6 9 t ∧ t.pc=0x2240#64 ∧ RegsPreserved [.x15] s t ∧
     ∀ a,t.getMem a=(s.setWord32 (.ofNat 64 (WireLow.base i+16)) ((s.getReg .x28).truncate 32)).getMem a := by
  let u:=ptrSym.res.toState s
  have run : Steps verifyImage s 4 7 u := symRun_sound ptrSym ptrCode s pc (by trivial)
  have addr : u.getReg .x15=BitVec.ofNat 64 (WireLow.base i) := by
    simp only [u,Result.toState_getReg,ptrSym.res,RegFile.get,E.eval,BinOp.eval,msk,stride,area,idx]
    change (((BitVec.ofNat 64 (i.val+1)+0xffffffff#64) &&& 0xffffffff#64)*24)+0x1c0000=_
    rw [index_mask i]
    change BitVec.ofNat 64 i.val*BitVec.ofNat 64 24+BitVec.ofNat 64 0x1c0000=BitVec.ofNat 64 (0x1c0000+24*i.val)
    rw [←BitVec.ofNat_mul,←BitVec.ofNat_add];congr 1;omega
  have target : u.getReg .x15+16=BitVec.ofNat 64 (WireLow.base i+16) := by
    rw [addr,BitVec.ofNat_add];rfl
  have ok : accessValid (u.getReg .x15+16) 4=true := by
    rw [target];have h:=i.isLt
    exact scratch_valid (WireLow.base i) 4 (by unfold WireLow.base;omega) (by unfold WireLow.base;omega) (by decide)
  let v:=(u.setWord32 (u.getReg .x15+16) ((u.getReg .x28).truncate 32)).setPC 0x21f0
  have f : fetch verifyImage u=some (.base (.SW .x15 .x28 16)) := (putCode.fetch u rfl).trans rfl
  have sw : Steps verifyImage u 1 1 v := (Steps.step f
    (WireOps.sw u _ _ _ 16 0x21f0 rfl rfl ok) (Steps.refl _)).of_eq rfl (by decide)
  have jt:=symRun_sound jumpSym jumpCode v rfl (by trivial)
  refine ⟨_,(run.trans sw).trans jt,rfl,?_,?_⟩
  · intro j hj;cases j <;> first | exact (hj (by decide)).elim | rfl
  · intro a
    change (u.setWord32 (u.getReg .x15+16) ((u.getReg .x28).truncate 32)).getMem a=_
    rw [target];rfl
#print axioms store_low
end ShrincsGolfCandidate.Caps2833.WireHigh
end
