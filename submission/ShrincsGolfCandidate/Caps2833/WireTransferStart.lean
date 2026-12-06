import ShrincsGolfCandidate.Caps2833.WirePass
import ShrincsGolfCandidate.Caps2833.Verify.Code
import ShrincsGolfCandidate.Caps2833.WireReadFinish
import ShrincsGolfCandidate.Caps2833.WireDecodeFrame
import ShrincsGolfCandidate.Caps2833.WireLaws

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireTransfer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireRoute
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
def startupWords : List (BitVec 32) := [0x0028069b#32,0x40d00533#32,0x01800713#32,0x02e50533#32,0x000127b7#32,0xc007879b#32,0x00f50533#32,0x08a80793#32,0x02079793#32,0x0207d793#32,0xf7800813#32,0x001c08b7#32,0x0088889b#32,0xfffff2b7#32,0x3402829b#32,0x03200313#32,0x001903b7#32,0xfff00e13#32,0x0ac00e93#32,0x08800f13#32,0x00011fb7#32,0xb50f8f9b#32,0x05c0006f#32]
theorem startupCode : CodeAt verifyImage 0x27b8#64 startupWords := Verify.Code.codeAt 1518 startupWords (by decide) (by decide +kernel)
def startupSeed (r : Bool) : SymState := {SymState.init with regs:={RegFile.init with r12:=.c 0,r16:=.c (.ofNat 64 (routeN r))}}
shrincs_block start0 := symRunAux {} startupWords 0x27b8 23 (startupSeed false)
shrincs_block start1 := symRunAux {} startupWords 0x27b8 23 (startupSeed true)
theorem seed_ready {s : MachineState} {r : Bool} (pc : s.pc=0x27b8#64) (route : s.getReg .x16=.ofNat 64 (routeN r)) (idx : s.getReg .x12=0) :
    (startupSeed r).toState s 0x27b8=s := by
  apply MachineState.ext' (a:=(startupSeed r).toState s 0x27b8) (b:=s) ?_ rfl rfl pc.symm rfl rfl rfl rfl
  funext reg
  cases reg <;> first | exact route.symm | exact idx.symm | rfl

theorem init_loop (s : MachineState) (r : Bool) (pc : s.pc=0x27b8#64)
    (route : s.getReg .x16=.ofNat 64 (routeN r)) (zero : s.getReg .x12=0) :
    ∃ t,Steps verifyImage s 23 26 t ∧ t.pc=0x286c#64 ∧ Cursor r 0 t ∧
      t.getReg .x11=s.getReg .x11 ∧ t.getReg .x2=s.getReg .x2 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      ∀ a,t.getMem a=s.getMem a := by
  cases r
  · have H := (symRunAux_sound {} verifyImage s startupWords 0x27b8 23 _ _ start0 startupCode
      (by intro o ho;change o∈([] : List Oblig) at ho;cases ho)).1
    rw [seed_ready pc route zero] at H
    exact ⟨_,H,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,fun _=>rfl⟩
  · have H := (symRunAux_sound {} verifyImage s startupWords 0x27b8 23 _ _ start1 startupCode
      (by intro o ho;change o∈([] : List Oblig) at ho;cases ho)).1
    rw [seed_ready pc route zero] at H
    exact ⟨_,H,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,fun _=>rfl⟩
theorem read_route (s : MachineState) (pc : s.pc=0x27b4#64) (valid : accessValid (s.getReg .x2+8) 8=true) :
    Steps verifyImage s 1 1 ((s.setReg .x16 (s.getMem (s.getReg .x2+8))).setPC 0x27b8) := by
  have C : CodeAt verifyImage 0x27b4#64 [0x00813803#32] := Verify.Code.codeAt 1517 _ (by decide) (by decide +kernel)
  have f : fetch verifyImage s=some (.base (.LD .x16 .x2 8)) := (C.fetch s pc).trans rfl
  apply (Steps.step f ?_ (Steps.refl _)).of_eq rfl (by decide)
  rw [classify_sound (show classify (.base (.LD .x16 .x2 8))=some (.load .d .x16 .x2 8) from rfl)]
  simp only [Micro.exec,LoadKind.width,LoadKind.read,pc,valid]
  rfl
#print axioms init_loop
#print axioms read_route
end ShrincsGolfCandidate.Caps2833.WireTransfer
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireTransfer WireDecodeFrame
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem steps_paid {im : Image} {s t : MachineState} {k c : Nat} (h : Steps im s k c t) : k≤c := by
  induction h with
  | refl => exact le_rfl
  | @step s t u i k c hf ex tail ih =>
    have positive : 1 ≤ instructionCycles i := by
      cases i with
      | base op => cases op <;> first | exact (by decide : 1≤1) | exact (by decide : 1≤4)
      | word op rd rs rt => cases op <;> first | exact (by decide : 1≤1) | exact (by decide : 1≤4)
      | _ => exact (by decide : 1≤1)
    omega

theorem stable_intact {s u t : MachineState} (ok : stackOK s) (inv : intact s u)
    (sp : t.getReg .x2=u.getReg .x2) (gp : t.getReg .x3=u.getReg .x3) (tp : t.getReg .x4=u.getReg .x4)
    (mem : MemEqOutside outputs u t) : intact s t := by
  obtain ⟨us,ug,ut,bank⟩:=inv
  obtain ⟨_,lo,hi,_⟩:=ok
  refine ⟨sp.trans us,gp.trans ug,tp.trans ut,?_⟩
  intro i
  rw [sp,mem]
  · exact bank i
  · intro j hj;right
    rw [us]
    have room:=i.isLt
    have big : ((s.getReg .x2-256)+BitVec.ofNat 64 (248-8*i.val)).toNat≥0xb00000 := by bv_omega
    change j∈[(0x190000,0x190000+53*24),(0x11000,0x11000+3888)] at hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with rfl|rfl <;> simp only <;> omega

def prepared (s : MachineState) (r : Bool) (m : Material) := s.pc=0x27b4#64 ∧
  s.getReg .x12=0 ∧ s.getReg .x11=0x1c1068#64 ∧ s.getMem (s.getReg .x2+8)=.ofNat 64 (routeN r) ∧
  (∀ i : Fin 172,fieldAt s i (m.nodes i)) ∧ extraInput s m

theorem accepted_suffix {s u : MachineState} (r : Bool) (m : Material) (ok : stackOK s) (inv : intact s u)
    (valid : Valid r m) (pre : prepared u r m) :
    ∃ (t : MachineState) (k c : Nat), Steps verifyImage u k c t ∧ k≤c ∧ c≤5058 ∧
      returned s t ∧ t.getReg .x10=0 ∧ outputAt t r m ∧ MemEqOutside outputs u t := by
  obtain ⟨pc,zero,base,rt,fields,inputs⟩:=pre
  have sp:=inv.1
  have al:=ok.1
  have lo:=ok.2.1
  have hi:=ok.2.2.1
  have vstk : accessValid (u.getReg .x2+8) 8=true := by
    rw [sp,show (s.getReg .x2-256)+8=BitVec.ofNat 64 ((s.getReg .x2).toNat-248) by bv_omega]
    simp [accessValid,rangeValid,BitVec.toNat_ofNat,MEMORY_BYTES];omega
  let v:=(u.setReg .x16 (u.getMem (u.getReg .x2+8))).setPC 0x27b8
  have uv (a : Word) : v.getMem a=u.getMem a := rfl
  have load : Steps verifyImage u 1 1 v := read_route u pc vstk
  obtain ⟨w,init,I,cursor,wbase,wsp,wgp,wtp,wm⟩:=init_loop v r rfl rt zero
  have inp : CursorState w r m 0 := by
    refine ⟨I,cursor,by intro j hj;omega,?_⟩
    intro i;simpa only [fieldAt,atWord,wm,uv] using fields i
  have ex : extraInput w m := by
    intro i;simpa only [atWord,wm,uv] using inputs i
  obtain ⟨x,n,c,tx,_,cb,xp,xv,mat,keep,fr⟩:=transfer r m valid w inp ex (wbase.trans base)
  have frame : MemEqOutside outputs u x := fun a ha=>(fr a ha).trans (wm a)
  have after : intact s x := stable_intact ok inv ((keep _ (by decide)).trans wsp)
    ((keep _ (by decide)).trans wgp) ((keep _ (by decide)).trans wtp) frame
  have ⟨last,ret,value,memory⟩:=exit_value ok after xp (restore_access s x ok after.1)
  have all:=((load.trans init).trans tx).trans last
  refine ⟨_,_,_,all,steps_paid all,by omega,ret,value.trans xv,?_,fun a ha=>(memory a).trans (frame a ha)⟩
  simpa only [outputAt,nodeAt,atWord,memory] using mat

theorem rejected_suffix {s u : MachineState} (ok : stackOK s) (inv : intact s u) (pc : u.pc=0x228c#64) :
    ∃ t,Steps verifyImage u 16 16 t ∧ returned s t ∧ t.getReg .x10=1 ∧ ∀ a,t.getMem a=u.getMem a := by
  have code : CodeAt verifyImage 0x228c#64 [0x00100513#32] := Verify.Code.codeAt 1187 _ (by decide) (by decide +kernel)
  let v:=(u.setReg .x10 1).setPC 0x2290
  have f : fetch verifyImage u=some (.base (.ADDI .x10 .x0 1)) := (code.fetch u pc).trans rfl
  have first : Steps verifyImage u 1 1 v := by
    apply (Steps.step f ?_ (Steps.refl _)).of_eq rfl (by decide)
    rw [classify_sound (show classify (.base (.ADDI .x10 .x0 1))=some (.alu .x10 .add (.reg .x0) (.imm 1)) from rfl)]
    simp only [Micro.exec,BinOp.eval,pc];rfl
  have keep : intact s v := inv
  have ⟨last,ret,value,mem⟩:=exit_value ok keep rfl (restore_access s v ok keep.1)
  exact ⟨_,first.trans last,ret,value,mem⟩
#print axioms accepted_suffix
#print axioms rejected_suffix
end ShrincsGolfCandidate.Caps2833.WireDecodeTail
end

section
namespace ShrincsGolfCandidate.Caps2833.WireDecodeTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open F5Caps2833.Wire F5Caps2833.Wire.RV WireTransfer WireDecodeFrame
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

def frontWrites (s : MachineState) := [((s.getReg .x2).toNat-256,(s.getReg .x2).toNat),
      (0x1c0000,0x1c0000+4248)]
def Front := ∀ (s : MachineState) (r : Bool) (raw : Raw),
    s.pc=0x1f30#64 → stackOK s → constantsAt verifyImage s → wireAt s raw →
    s.getReg .x10=.ofNat 64 (routeN r) →
    ∃ (u : MachineState) (n c : Nat), Steps verifyImage s n c u ∧ intact s u ∧ MemEqOutside (frontWrites s) s u ∧
      (match decode r raw with
      | none => c+16≤38761 ∧ u.pc=0x228c#64
      | some m => c+5058≤38761 ∧ prepared u r m)

theorem compose (parse : Front) : DecodeSpec := by
  intro s r raw pc stack ro wire route
  obtain ⟨u,n,c,start,inv,fr,claim⟩:=parse s r raw pc stack ro wire route
  cases dst:decode r raw with
  | none =>
    rw [dst] at claim
    obtain ⟨t,out,ret,value,memory⟩:=rejected_suffix stack inv claim.2
    have H:=start.trans out
    refine ⟨_,_,_,H,steps_paid H,claim.1,ret,?_,value⟩
    intro a ha;rw [memory];apply fr a;intro z hz
    exact ha z (List.mem_append_left outputs hz)
  | some m =>
    rw [dst] at claim
    obtain ⟨t,k,cc,tail,_,cap,ret,value,mat,bodyfr⟩:=accepted_suffix r m stack inv (valid_decode dst) claim.2
    have H:=start.trans tail
    refine ⟨_,_,_,H,steps_paid H,by omega,ret,?_,value,mat⟩
    intro a ha
    exact (bodyfr a (fun z hz=>ha z (List.mem_append_right (frontWrites s) hz))).trans
      (fr a (fun z hz=>ha z (List.mem_append_left outputs hz)))
#print axioms compose
end ShrincsGolfCandidate.Caps2833.WireDecodeTail
end
